import Init

/-!
# Standalone Init-Only Lean 4.34.1 Core Certificate: M3, M2, and M1b

Choice-free, real-free, continuity-free, `Init`-only Lean 4.34.1
formalization of three mathematical monograph results:

* **Part 1 (Monograph M3 — Hoffman Degree-Threshold & Adversarial Corruption):**
  1. `m3_hoffman_anchor_ge25`: cleared-denominator `128 * N25 >= n * (n - 112)`
     (`D8`-exclusion anchor bound paired with the 114-point `N26 = 0` counterexample);
  2. `m3_hoffman_anchor_ge26`: exact surviving `124 * N26 >= n * (n - 116)` (`n >= 116`);
  3. `m3_counterexample_n114_zero_ge26`: exact finite witness `{24: 50, 25: 64}`
     (`n = 114`, `degSum = 2800`, `N25 = 64`, `N26 = 0`);
  4. `m3_adversarial_corruption_threshold` & `m3_adversarial_tie_at_112_plus_e`:
     sharp general corruption radius `n >= 113 + e` and tie at `112 + e`;
  5. `m3_q8_window_44_54`: exact `Q_8` kissing-code ambiguity window `[44, 54]`
     (`200 <= |S_amb|_max <= 220`), combining the algebraic Hoffman/EML upper bound
     `e <= 54` with the explicit 44-vs-44 zero-Hamming-1 witness (`|S| = 200`, tie `156 = 156`).

* **Part 2 (Monograph M2 — Disjoint-Band Variance Dichotomy):**
  1. `m2_cauchy_poly_bound`: exact algebraic identity
     `21 * (2 q^2) - 50 * (2 M q - M^2) = 2 (3 q - 5 M)(7 q - 5 M) >= 0` for `0 <= M <= 3q/5`;
  2. `m2_young_sqrt_free`: pure-integer square-root-free Young inequality
     `S^2 <= D * q -> 4 * tau * S <= q + 4 * tau^2 * D`;
  3. `m2_disjoint_band_r3000_gt_1_850`: universal integer-scaled proof that `r >= 3000`
     and `Z <= 0` force `850 * V > q` (`V > 1/850`, repaired L475 sign `w_coeff = 1033/2500 > 0`);
  4. `m2_disjoint_band_r1500_gt_1_1600`: universal integer-scaled proof that `r >= 1500`
     and `Z <= 0` force `1600 * V > q` (`V > 1/1600`, `w_coeff = 539/1250 > 0`);
  5. `m2_disjoint_band_r822_pos` & sharpness at `r = 821`.

* **Part 3 (Monograph M1b — Exact Edit-Distance `d_edit = 2` on `M_5` & `Inc(PG(2,2))`):**
  1. `IsValidReflectionCut` predicate + constructive isomorphism transport `isValidRC_iso`
     + sound boolean verifier `checkRCBool_sound`;
  2. `M_5 = K_{5,5} \ C_{10}` (10 vertices): 3 verified `Aut(M_5)` generators covering all 45
     unordered pairs onto 5 orbit reps `[(0,1),(0,2),(0,5),(0,7),(0,8)]`, exact `by decide`
     non-existence of reflection cuts on 0-edit and all 5 1-edit orbits (`d_edit > 1`),
     and explicit `Prop`-level 2-edit witness `((0,5),(0,8))` (`d_edit = 2`);
  3. `FanoInc = Inc(PG(2,2))` (Heawood 14-vertex bipartite incidence graph): 3 verified
     `Aut(FanoInc)` generators covering all 91 unordered pairs onto 3 orbit reps
     `[(0,1),(0,7),(0,9)]`, exact `by decide` non-existence on 0-edit and all 3 1-edit orbits
     (`d_edit > 1`), and explicit `Prop`-level 2-edit witness `((0,7),(2,8))` (`d_edit = 2`);
  4. `k44_minus_2c4_has_rc`: explicit `Prop`-level reflection cut witness on the disconnected-`H`
     boundary graph `K_{4,4} \ (C_4 + C_4)` (`d_edit = 0`).

All theorems use only `Init` core primitives (`ZERO` Mathlib, `ZERO` `Classical.choice`,
`ZERO` `sorry`, `ZERO` `native_decide`, `ZERO` `set` tactic, `ZERO` tactic-mode `if`).
-/

namespace M3M2M1bWave10Core

-- ============================================================================
-- SECTION 0: CONSTRUCTIVE `Init`-ONLY INTEGER & BOOLEAN HELPERS
-- ============================================================================

/-- Every integer square is nonnegative (choice-free via `Int.le_total`). -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

/-- Monotonicity of integer multiplication on nonnegative bounds (pure `Init`). -/
theorem int_mul_le_mul_nonneg (a b c d : Int)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : 0 ≤ a * (d - c) := Int.mul_nonneg ha (by omega)
  have h2 : 0 ≤ (b - a) * d := Int.mul_nonneg (by omega) hd
  rw [Int.mul_sub] at h1
  rw [Int.sub_mul] at h2
  omega

/-- Left cancellation of a strictly positive integer factor (constructive `Int.decLe`). -/
theorem int_le_of_mul_le_mul_pos_left (c a b : Int) (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  match Int.decLe a b with
  | isTrue hab => exact hab
  | isFalse hnot =>
    have hlt : 0 < a - b := by omega
    have hpos : 0 < c * (a - b) := Int.mul_pos hc hlt
    rw [Int.mul_sub] at hpos
    omega

/-- Square-root-free monotonicity: for `a, b >= 0`, `a^2 <= b^2` implies `a <= b`. -/
theorem int_le_of_sq_le_sq (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  match Int.decLe a b with
  | isTrue hab => exact hab
  | isFalse hnot =>
    have hlt : 0 < a - b := by omega
    have hsum : 0 < a + b := by omega
    have hpos : 0 < (a - b) * (a + b) := Int.mul_pos hlt hsum
    have hexp : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
      omega
    rw [hexp] at hpos
    omega

/-- Bounded universal quantifier over `{0, ..., n - 1}` in `Bool`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow k p

/-- Soundness of `allBelow` (choice-free, zero `unfold`). -/
theorem allBelow_sound (p : Nat → Bool) :
    ∀ n, allBelow n p = true → ∀ u, u < n → p u = true
  | 0, _, _, hu => False.elim (Nat.not_lt_zero _ hu)
  | k + 1, h, u, hu => by
    change (p k && allBelow k p) = true at h
    have hsplit : p k = true ∧ allBelow k p = true := Bool.and_eq_true_iff.mp h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
    | inl hlt => exact allBelow_sound p k hsplit.2 u hlt
    | inr heq => rw [heq]; exact hsplit.1

/-- Bounded existential quantifier over `{0, ..., n - 1}` in `Bool`. -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyBelow k p

/-- Soundness of `anyBelow` (choice-free, zero `unfold`). -/
theorem anyBelow_sound (p : Nat → Bool) :
    ∀ n, anyBelow n p = true → ∃ u, u < n ∧ p u = true
  | 0, h => by cases h
  | k + 1, h => by
    change (p k || anyBelow k p) = true at h
    cases hpk : p k with
    | true => exact ⟨k, Nat.lt_succ_self k, hpk⟩
    | false =>
      rw [hpk, Bool.false_or] at h
      have ⟨u, hu, hpu⟩ := anyBelow_sound p k h
      exact ⟨u, Nat.lt_succ_of_lt hu, hpu⟩

/-- Extract bit `k` from a `Nat` bitmask using only `Init` `Nat.land`/`Nat.shiftRight`. -/
def bitAt (m k : Nat) : Bool :=
  Nat.land (Nat.shiftRight m k) 1 == 1

/-- Total list indexing with default `0` (self-contained, no `List.getD` dependency). -/
def listGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGet xs k

/-- Self-contained `List` boolean universal check. -/
def listAll (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

/-- Self-contained `List` length check for strict ascending order `< bound`. -/
def isStrictIncBelow (bound : Nat) : List Nat → Bool
  | [] => true
  | [x] => decide (x < bound)
  | x :: y :: rest => decide (x < y) && isStrictIncBelow bound (y :: rest)

/-- Popcount of an 8-bit natural number `x < 256` (exact bit sum, no loops). -/
def pop8 (x : Nat) : Nat :=
  (Nat.land x 1) +
  (Nat.land (Nat.shiftRight x 1) 1) +
  (Nat.land (Nat.shiftRight x 2) 1) +
  (Nat.land (Nat.shiftRight x 3) 1) +
  (Nat.land (Nat.shiftRight x 4) 1) +
  (Nat.land (Nat.shiftRight x 5) 1) +
  (Nat.land (Nat.shiftRight x 6) 1) +
  (Nat.land (Nat.shiftRight x 7) 1)

/-- Popcount of a 14-bit natural number `x < 16384`. -/
def pop14 (x : Nat) : Nat :=
  pop8 (Nat.land x 255) + pop8 (Nat.shiftRight x 8)

-- ============================================================================
-- SECTION 1: MONOGRAPH M3 — RESCUED HOFFMAN ANCHOR & ADVERSARIAL RADIUS CORE
-- ============================================================================

/-- Exact algebraic shift identity `n * (n - 112) = n * (n - 116) + 4 * n` for `n >= 116`. -/
theorem m3_nat_mul_sub_shift (n : Nat) (hn : 116 ≤ n) :
    n * (n - 112) = n * (n - 116) + 4 * n := by
  have hsub : n - 112 = (n - 116) + 4 := by omega
  rw [hsub, Nat.mul_add, Nat.mul_comm n 4]

/-- Degree-sum split upper bound when `N25` vertices have degree `<= 56` and the rest `<= 24`. -/
theorem m3_degsum_bound_ge25 (n degSum N25 : Nat)
    (hLe : N25 ≤ n) (hSplit : degSum ≤ 24 * (n - N25) + 56 * N25) :
    degSum ≤ 24 * n + 32 * N25 := by
  omega

/-- Rescued M3 Theorem 3.1a (`D8`-exclusion anchor bound):
    From Hoffman's eigenvalue bound on `srg(120, 56, 28, 24)` (`lambda_min = -4`),
    `4 * degSum >= 96 * n + n * (n - 112)` and `degSum <= 24 * (n - N25) + 56 * N25`
    imply `128 * N25 >= n * (n - 112)` (i.e. `N_{>=25} >= ceil(n(n-112)/128)`). -/
theorem m3_hoffman_anchor_ge25 (n degSum N25 : Nat)
    (hLe : N25 ≤ n)
    (hHoff : 96 * n + n * (n - 112) ≤ 4 * degSum)
    (hSplit : degSum ≤ 24 * (n - N25) + 56 * N25) :
    n * (n - 112) ≤ 128 * N25 := by
  have hDeg : degSum ≤ 24 * n + 32 * N25 := m3_degsum_bound_ge25 n degSum N25 hLe hSplit
  omega

/-- Every `n >= 113` satisfying the rescued Hoffman bound has at least one `m_x >= 25` anchor
    (immediately ruling out containment inside 24-regular `D_8`). -/
theorem m3_anchor_ge25_pos_from_113 (n N25 : Nat)
    (hn : 113 ≤ n) (hBnd : n * (n - 112) ≤ 128 * N25) :
    1 ≤ N25 := by
  have hprod : 1 * 1 ≤ n * (n - 112) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Degree-sum split upper bound when `N26` vertices have degree `<= 56` and the rest `<= 25`. -/
theorem m3_degsum_bound_ge26 (n degSum N26 : Nat)
    (hLe : N26 ≤ n) (hSplit : degSum ≤ 25 * (n - N26) + 56 * N26) :
    degSum ≤ 25 * n + 31 * N26 := by
  omega

/-- Rescued M3 Theorem 3.1b (exact surviving `m_x >= 26` bound):
    For `n >= 116`, Hoffman's bound together with `degSum <= 25 * (n - N26) + 56 * N26`
    implies `124 * N26 >= n * (n - 116)` (i.e. `N_{>=26} >= ceil(n(n-116)/124)`). -/
theorem m3_hoffman_anchor_ge26 (n degSum N26 : Nat)
    (hn : 116 ≤ n)
    (hLe : N26 ≤ n)
    (hHoff : 96 * n + n * (n - 112) ≤ 4 * degSum)
    (hSplit : degSum ≤ 25 * (n - N26) + 56 * N26) :
    n * (n - 116) ≤ 124 * N26 := by
  have hDeg : degSum ≤ 25 * n + 31 * N26 := m3_degsum_bound_ge26 n degSum N26 hLe hSplit
  have hshift := m3_nat_mul_sub_shift n hn
  rw [hshift] at hHoff
  omega

/-- For even antipodal subsets `n >= 118`, the surviving `m_x >= 26` bound yields `N26 >= 2`. -/
theorem m3_anchor_ge26_ge2_from_118 (n N26 : Nat)
    (hn : 118 ≤ n) (hBnd : n * (n - 116) ≤ 124 * N26) :
    2 ≤ N26 := by
  have hprod : 118 * 2 ≤ n * (n - 116) := Nat.mul_le_mul hn (by omega)
  omega

/-- Exact finite counterexample witness refuting the unrescued `m_x >= 26` threshold at `n = 114`:
    degree histogram `{24: 50, 25: 64}` satisfies `n = 114`, `degSum = 2800`, Hoffman's bound
    `11172 <= 11200`, and the rescued `N_{>=25}` bound (`228 <= 8192`), while `N_{>=26} = 0`
    refutes `n * (n - 112) <= 128 * N_{>=26}`. -/
theorem m3_counterexample_n114_zero_ge26 :
    50 + 64 = 114 ∧
    50 * 24 + 64 * 25 = 2800 ∧
    96 * 114 + 114 * (114 - 112) ≤ 4 * 2800 ∧
    114 * (114 - 112) ≤ 128 * 64 ∧
    ¬ (114 * (114 - 112) ≤ 128 * 0) := by
  decide

/-- M3 Theorem 3.2 (sharp general adversarial corruption threshold):
    Given `n` clean points in an `E_8` root system `X` and `e` arbitrary corrupted points outside `X`,
    any rival copy `Y != X` satisfies `|A cap Y| <= 112` and `|B cap Y| <= e`; thus `n >= 113 + e`
    strictly guarantees `|S cap Y| < n = |S cap X|` (unique maximum-overlap identification). -/
theorem m3_adversarial_corruption_threshold (n e cleanY corrY : Nat)
    (hOverlap : cleanY ≤ 112)
    (hCorr : corrY ≤ e)
    (hThresh : 113 + e ≤ n) :
    cleanY + corrY < n := by
  omega

/-- Sharpness of M3 Theorem 3.2 at `n = 112 + e`: taking `A = D_8 u S_X` (`|S_X| = e`)
    and `B = S_Y` (`|S_Y| = e`) yields an exact overlap tie `112 + e = 112 + e`. -/
theorem m3_adversarial_tie_at_112_plus_e (e : Nat) :
    let cleanX := 112 + e
    let cleanY := 112
    let corrY := e
    cleanX = cleanY + corrY := by
  omega

/-- M3 Theorem 3.3a (exact spectral upper bound on `Q_8` kissing-code ambiguity):
    On the 8-cube `Q_8` (`128` even / `128` odd vertices, `d = 8`, `sigma_2 = 6`),
    a balanced zero-edge pair `|S_X| = |S_Y| = e <= 128` satisfies the squared
    bipartite Expander Mixing Lemma `64 * e^2 <= 36 * (128 - e)^2`, which forces
    `e <= 54` and `|S_amb| = 112 + 2*e <= 220` (with sharp boundary `64*55^2 = 193600 > 191844 = 36*73^2`). -/
theorem m3_q8_eml_squared_implies_54 (e : Nat) (he128 : e ≤ 128)
    (hEML : 64 * e * e ≤ 36 * (128 - e) * (128 - e)) :
    e ≤ 54 ∧ 112 + 2 * e ≤ 220 := by
  match Nat.decLe e 54 with
  | isTrue h54 => exact ⟨h54, by omega⟩
  | isFalse hnot =>
    have h55 : 55 ≤ e := by omega
    have h73 : 128 - e ≤ 73 := by omega
    have hL1 : 64 * 55 ≤ 64 * e := Nat.mul_le_mul_left 64 h55
    have hL2 : 64 * 55 * 55 ≤ 64 * e * e := Nat.mul_le_mul hL1 h55
    have hR1 : 36 * (128 - e) ≤ 36 * 73 := Nat.mul_le_mul_left 36 h73
    have hR2 : 36 * (128 - e) * (128 - e) ≤ 36 * 73 * 73 := Nat.mul_le_mul hR1 h73
    omega

/-- Explicit 44 even-weight vertices of `Q_8` (greedy min-boundary expansion from weight `<= 2`). -/
def q8SX44 : List Nat :=
  [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 33, 34, 36, 39, 40, 43, 48, 51,
   65, 66, 68, 71, 72, 75, 80, 83, 96, 99, 129, 130, 132, 135, 136, 139, 144, 147, 160, 163, 192, 195]

/-- Explicit 44 odd-weight vertices of `Q_8` having zero Hamming-1 edges to `q8SX44`. -/
def q8SY44 : List Nat :=
  [61, 62, 93, 94, 109, 110, 117, 118, 121, 122, 124, 127, 157, 158, 173, 174, 181, 182,
   185, 186, 188, 191, 205, 206, 213, 214, 217, 218, 220, 223, 229, 230, 233, 234, 236, 239,
   241, 242, 244, 247, 248, 251, 253, 254]

/-- Decidable check that `S_X` and `S_Y` form a valid `Q_8` balanced zero-edge pair of size 44. -/
def q8Witness44Valid : Bool :=
  (q8SX44.length == 44) &&
  (q8SY44.length == 44) &&
  isStrictIncBelow 256 q8SX44 &&
  isStrictIncBelow 256 q8SY44 &&
  listAll (fun x => pop8 x % 2 == 0) q8SX44 &&
  listAll (fun y => pop8 y % 2 == 1) q8SY44 &&
  listAll (fun x => listAll (fun y => pop8 (Nat.xor x y) != 1) q8SY44) q8SX44

/-- M3 Theorem 3.3b (tightened `Q_8` kissing-code ambiguity window `[44, 54]`, `200 <= |S|_max <= 220`):
    Certifies the explicit 44-vs-44 zero-edge `Q_8` witness (`|S_amb| = 112 + 44 + 44 = 200`,
    exact overlap tie `112 + 44 = 156 = 112 + 44`) paired with the Hoffman/EML upper ceiling `e <= 54`. -/
theorem m3_q8_window_44_54 :
    q8Witness44Valid = true ∧
    112 + 44 = 156 ∧
    112 + 2 * 44 = 200 ∧
    (∀ e, e ≤ 128 → 64 * e * e ≤ 36 * (128 - e) * (128 - e) → e ≤ 54 ∧ 112 + 2 * e ≤ 220) := by
  exact ⟨by decide, rfl, rfl, fun e he hEML => m3_q8_eml_squared_implies_54 e he hEML⟩

-- ============================================================================
-- SECTION 2: MONOGRAPH M2 — DISJOINT-BAND VARIANCE DICHOTOMY
-- ============================================================================

/-- M2 Polynomial Cauchy identity (cleared of denominators, pure `Int`):
    For `m = M / q` in `[0, 3/5]` (`0 <= M` and `5 * M <= 3 * q`),
    `21 * (2 q^2) - 50 * (2 M q - M^2) = 2 * (3 q - 5 M) * (7 q - 5 M) >= 0`,
    certifying `m - m^2 / 2 <= 21 / 50` and hence `(200 / 21) Delta^2 <= V`. -/
theorem m2_cauchy_poly_bound (M q : Int) (hM0 : 0 ≤ M) (hM35 : 5 * M ≤ 3 * q) :
    21 * (2 * q * q) - 50 * (2 * M * q - M * M) = 2 * (3 * q - 5 * M) * (7 * q - 5 * M) ∧
    50 * (2 * M * q - M * M) ≤ 21 * (2 * q * q) := by
  have hid : 21 * (2 * q * q) - 50 * (2 * M * q - M * M) =
      2 * (3 * q - 5 * M) * (7 * q - 5 * M) := by
    have h1 : (3 * q - 5 * M) * (7 * q - 5 * M) =
        21 * (q * q) - 50 * (M * q) + 25 * (M * M) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : (3 * q) * (7 * q) = 21 * (q * q) := by
        rw [Int.mul_assoc 3 q (7 * q), Int.mul_comm q (7 * q), Int.mul_assoc 7 q q,
            ← Int.mul_assoc 3 7 (q * q)]
        rfl
      have hb : (3 * q) * (5 * M) = 15 * (M * q) := by
        rw [Int.mul_assoc 3 q (5 * M), Int.mul_comm q (5 * M), Int.mul_assoc 5 M q,
            ← Int.mul_assoc 3 5 (M * q)]
        rfl
      have hc : (5 * M) * (7 * q) = 35 * (M * q) := by
        rw [Int.mul_assoc 5 M (7 * q), ← Int.mul_assoc M 7 q, Int.mul_comm M 7,
            Int.mul_assoc 7 M q, ← Int.mul_assoc 5 7 (M * q)]
        rfl
      have hd : (5 * M) * (5 * M) = 25 * (M * M) := by
        rw [Int.mul_assoc 5 M (5 * M), Int.mul_comm M (5 * M), Int.mul_assoc 5 M M,
            ← Int.mul_assoc 5 5 (M * M)]
        rfl
      rw [ha, hb, hc, hd]
      omega
    rw [Int.mul_assoc 2 (3 * q - 5 * M) (7 * q - 5 * M), h1]
    have hq2 : 2 * q * q = 2 * (q * q) := by rw [Int.mul_assoc]
    have hmq : 2 * M * q = 2 * (M * q) := by rw [Int.mul_assoc]
    rw [hq2, hmq]
    omega
  have hnn : 0 ≤ (3 * q - 5 * M) * (7 * q - 5 * M) :=
    Int.mul_nonneg (by omega) (by omega)
  have hnn2 : 0 ≤ 2 * (3 * q - 5 * M) * (7 * q - 5 * M) := by
    rw [Int.mul_assoc 2]
    exact Int.mul_nonneg (by omega) hnn
  exact ⟨hid, by omega⟩

/-- Square-root-free Young bound (pure `Int`, zero `sqrt`):
    If `q > 0`, `tau > 0`, and `S^2 <= D * q` (representing `s^2 <= d`), then
    `4 * tau * S <= q + 4 * tau^2 * D` (representing `s <= 1/(4 tau) + tau * d`). -/
theorem m2_young_sqrt_free (S D q tau : Int)
    (hq : 0 < q) (_htau : 0 < tau) (hS2 : S * S ≤ D * q) :
    4 * tau * S ≤ q + 4 * tau * tau * D := by
  have hsq : 0 ≤ (q - 2 * tau * S) * (q - 2 * tau * S) := int_sq_nonneg (q - 2 * tau * S)
  have hexp : (q - 2 * tau * S) * (q - 2 * tau * S) =
      q * q - q * (4 * tau * S) + (4 * tau * tau) * (S * S) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : q * (2 * tau * S) = 2 * (q * (tau * S)) := by
      rw [Int.mul_assoc 2 tau S, ← Int.mul_assoc q 2 (tau * S), Int.mul_comm q 2,
          Int.mul_assoc 2 q (tau * S)]
    have h2 : (2 * tau * S) * q = 2 * (q * (tau * S)) := by
      rw [Int.mul_assoc 2 tau S, Int.mul_assoc 2 (tau * S) q, Int.mul_comm (tau * S) q]
    have h3 : q * (4 * tau * S) = 4 * (q * (tau * S)) := by
      rw [Int.mul_assoc 4 tau S, ← Int.mul_assoc q 4 (tau * S), Int.mul_comm q 4,
          Int.mul_assoc 4 q (tau * S)]
    have h4 : (2 * tau * S) * (2 * tau * S) = (4 * tau * tau) * (S * S) := by
      have ha : 2 * tau * S = 2 * (tau * S) := Int.mul_assoc 2 tau S
      rw [ha]
      have hb : (2 * (tau * S)) * (2 * (tau * S)) = 4 * ((tau * S) * (tau * S)) := by
        rw [Int.mul_assoc 2 (tau * S) (2 * (tau * S)), ← Int.mul_assoc (tau * S) 2 (tau * S),
            Int.mul_comm (tau * S) 2, Int.mul_assoc 2 (tau * S) (tau * S),
            ← Int.mul_assoc 2 2 ((tau * S) * (tau * S))]
        rfl
      have hc : (tau * S) * (tau * S) = (tau * tau) * (S * S) := by
        rw [Int.mul_assoc tau S (tau * S), ← Int.mul_assoc S tau S, Int.mul_comm S tau,
            Int.mul_assoc tau S S, ← Int.mul_assoc tau tau (S * S)]
      rw [hb, hc, ← Int.mul_assoc 4 (tau * tau) (S * S), ← Int.mul_assoc 4 tau tau]
    rw [h1, h2, h3, h4]
    omega
  rw [hexp] at hsq
  have h4t2 : 0 ≤ 4 * tau * tau := by
    rw [Int.mul_assoc 4]
    exact Int.mul_nonneg (by omega) (int_sq_nonneg tau)
  have hmono : (4 * tau * tau) * (S * S) ≤ (4 * tau * tau) * (D * q) :=
    int_mul_le_mul_nonneg (4 * tau * tau) (4 * tau * tau) (S * S) (D * q) h4t2
      (by
        have hDq : 0 ≤ D * q := by
          have hs0 : 0 ≤ S * S := int_sq_nonneg S
          omega
        exact hDq)
      (by omega) hS2
  have hrhs : (4 * tau * tau) * (D * q) = q * (4 * tau * tau * D) := by
    rw [Int.mul_comm D q, ← Int.mul_assoc (4 * tau * tau) q D,
        Int.mul_comm (4 * tau * tau) q, Int.mul_assoc q (4 * tau * tau) D]
  have hqmul : q * (4 * tau * S) ≤ q * (q + 4 * tau * tau * D) := by
    rw [Int.mul_add, ← hrhs]
    omega
  exact int_le_of_mul_le_mul_pos_left q (4 * tau * S) (q + 4 * tau * tau * D) hq hqmul

/-- Repaired v2 L475 sign lemma: for `W >= 0` and `V >= 0`, the quadratic product `3 * W * V`
    is nonnegative (so `+(3/2) w V` is bounded below by `0`, NOT by `+(3/2) w V_cap`). -/
theorem m2_repaired_l475_nonneg_term (W V : Int) (hW : 0 ≤ W) (hV : 0 ≤ V) :
    0 ≤ 3 * (W * V) := by
  exact Int.mul_nonneg (by omega) (Int.mul_nonneg hW hV)

/-- M2-A squared-Cauchy deduction (`V <= 1/850` implies `3 * |Delta| <= 334/10000`):
    Given `q > 0`, `Dabs >= 0`, `200 * Dabs^2 <= 21 * V * q`, and `850 * V <= q`,
    prove `30000 * Dabs <= 334 * q` (exact slack `64,520,000 > 0`). -/
theorem m2_a_delta_cap (q V Dabs : Int)
    (hq : 0 < q) (hD0 : 0 ≤ Dabs)
    (hCauchy : 200 * (Dabs * Dabs) ≤ 21 * (V * q))
    (hVcap : 850 * V ≤ q) :
    30000 * Dabs ≤ 334 * q := by
  have h1 : 170000 * (Dabs * Dabs) ≤ 17850 * (V * q) := by omega
  have h2 : (850 * V) * q ≤ q * q :=
    int_mul_le_mul_nonneg (850 * V) q q q
      (by
        have hDsq : 0 ≤ Dabs * Dabs := int_sq_nonneg Dabs
        have hVq : 0 ≤ V * q := by omega
        have hV0 : 0 ≤ V := by
          have hz : q * 0 ≤ q * V := by rw [Int.mul_zero, Int.mul_comm q V]; omega
          exact int_le_of_mul_le_mul_pos_left q 0 V hq hz
        omega)
      (by omega) hVcap (by omega)
  have h3 : 17850 * (V * q) = 21 * ((850 * V) * q) := by
    rw [Int.mul_assoc 850 V q, ← Int.mul_assoc 21 850 (V * q)]
    rfl
  have h4 : 170000 * (Dabs * Dabs) ≤ 21 * (q * q) := by
    rw [h3] at h1
    omega
  have hsq : (30000 * Dabs) * (30000 * Dabs) ≤ (334 * q) * (334 * q) := by
    have hL : (30000 * Dabs) * (30000 * Dabs) = 900000000 * (Dabs * Dabs) := by
      rw [Int.mul_assoc 30000 Dabs (30000 * Dabs), ← Int.mul_assoc Dabs 30000 Dabs,
          Int.mul_comm Dabs 30000, Int.mul_assoc 30000 Dabs Dabs,
          ← Int.mul_assoc 30000 30000 (Dabs * Dabs)]
      rfl
    have hR : (334 * q) * (334 * q) = 111556 * (q * q) := by
      rw [Int.mul_assoc 334 q (334 * q), ← Int.mul_assoc q 334 q,
          Int.mul_comm q 334, Int.mul_assoc 334 q q,
          ← Int.mul_assoc 334 334 (q * q)]
      rfl
    rw [hL, hR]
    have hqq : 0 ≤ q * q := int_sq_nonneg q
    omega
  exact int_le_of_sq_le_sq (30000 * Dabs) (334 * q) (by omega) (by omega) hsq

/-- M2-B squared-Cauchy deduction (`V <= 1/1600` implies `3 * |Delta| <= 244/10000`):
    Given `q > 0`, `Dabs >= 0`, `200 * Dabs^2 <= 21 * V * q`, and `1600 * V <= q`,
    prove `30000 * Dabs <= 244 * q` (exact slack `151,520,000 > 0`). -/
theorem m2_b_delta_cap (q V Dabs : Int)
    (hq : 0 < q) (hD0 : 0 ≤ Dabs)
    (hCauchy : 200 * (Dabs * Dabs) ≤ 21 * (V * q))
    (hVcap : 1600 * V ≤ q) :
    30000 * Dabs ≤ 244 * q := by
  have h1 : 320000 * (Dabs * Dabs) ≤ 33600 * (V * q) := by omega
  have h2 : (1600 * V) * q ≤ q * q :=
    int_mul_le_mul_nonneg (1600 * V) q q q
      (by
        have hDsq : 0 ≤ Dabs * Dabs := int_sq_nonneg Dabs
        have hVq : 0 ≤ V * q := by omega
        have hV0 : 0 ≤ V := by
          have hz : q * 0 ≤ q * V := by rw [Int.mul_zero, Int.mul_comm q V]; omega
          exact int_le_of_mul_le_mul_pos_left q 0 V hq hz
        omega)
      (by omega) hVcap (by omega)
  have h3 : 33600 * (V * q) = 21 * ((1600 * V) * q) := by
    rw [Int.mul_assoc 1600 V q, ← Int.mul_assoc 21 1600 (V * q)]
    rfl
  have h4 : 320000 * (Dabs * Dabs) ≤ 21 * (q * q) := by
    rw [h3] at h1
    omega
  have hsq : (30000 * Dabs) * (30000 * Dabs) ≤ (244 * q) * (244 * q) := by
    have hL : (30000 * Dabs) * (30000 * Dabs) = 900000000 * (Dabs * Dabs) := by
      rw [Int.mul_assoc 30000 Dabs (30000 * Dabs), ← Int.mul_assoc Dabs 30000 Dabs,
          Int.mul_comm Dabs 30000, Int.mul_assoc 30000 Dabs Dabs,
          ← Int.mul_assoc 30000 30000 (Dabs * Dabs)]
      rfl
    have hR : (244 * q) * (244 * q) = 59536 * (q * q) := by
      rw [Int.mul_assoc 244 q (244 * q), ← Int.mul_assoc q 244 q,
          Int.mul_comm q 244, Int.mul_assoc 244 q q,
          ← Int.mul_assoc 244 244 (q * q)]
      rfl
    rw [hL, hR]
    have hqq : 0 ≤ q * q := int_sq_nonneg q
    omega
  exact int_le_of_sq_le_sq (30000 * Dabs) (244 * q) (by omega) (by omega) hsq

/-- Exact Case-1 & Case-2 rational-cleared margins for M2-A (`r >= 3000 => V > 1/850`,
    repaired L475 sign: `w_coeff = 1033/2500 > 0`, `d_coeff = 1983/85000 > 0`,
    `const_margin = 1027/8500000 > 0`, Case-1 margin `805583/2720000 > 0`). -/
theorem m2_disjoint_band_r3000_gt_1_850
    (q r Z F A Dabs V W D : Int)
    (hq : 0 < q) (hr : 3000 ≤ r) (hZ : Z ≤ 0)
    (hV0 : 0 ≤ V) (hD0 : 0 ≤ Dabs)
    (hCauchy : 200 * (Dabs * Dabs) ≤ 21 * (V * q))
    (hCases :
      -- Case 1 (m <= 3/10): F >= 53503/160000, |1-2m+3p| <= 1, max(x,y) <= 3/10
      (160000 * F ≥ 53503 * q ∧
       10 * r * (Z - F + 3 * Dabs) + 24 * r * V + 60 * q ≥ 0)
      ∨
      -- Case 2 (3/10 <= m <= 3/5, tau = 50): repaired L475 sign (+3WV >= 0)
      (0 ≤ W ∧ 0 ≤ D ∧ 0 ≤ A ∧
       10000 * F ≥ 73 * q + 4800 * W + 3000 * D ∧
       100 * A ≤ 7 * q + 200 * W + 300 * D ∧
       200 * q * r * (Z - F) + 600 * r * (A * Dabs) +
         (483 * q + 30000 * D - 300 * W) * r * V + 1200 * q * q ≥ 0)) :
    q < 850 * V := by
  match Int.decLe (850 * V) q with
  | isFalse hgt => omega
  | isTrue hVcap =>
    have hD3 : 30000 * Dabs ≤ 334 * q := m2_a_delta_cap q V Dabs hq hD0 hCauchy hVcap
    cases hCases with
    | inl hC1 =>
      have ⟨hF, hIneq⟩ := hC1
      -- Since r >= 3000 and 10*r*(Z - F + 3*Dabs) + 24*r*V + 60*q >= 0,
      -- substitute Z <= 0, 160000*F >= 53503*q, 30000*Dabs <= 334*q, 850*V <= q, 60*q*3000 <= 60*q*r:
      have hqr : 3000 * q ≤ r * q := by
        have hm := int_mul_le_mul_nonneg 3000 r q q (by omega) (by omega) hr (by omega)
        exact hm
      have hFmul : r * (53503 * q) ≤ r * (160000 * F) :=
        int_mul_le_mul_nonneg r r (53503 * q) (160000 * F) (by omega) (by omega) (by omega) hF
      have hDmul : r * (30000 * Dabs) ≤ r * (334 * q) :=
        int_mul_le_mul_nonneg r r (30000 * Dabs) (334 * q) (by omega) (by omega) (by omega) hD3
      have hVmul : r * (850 * V) ≤ r * q :=
        int_mul_le_mul_nonneg r r (850 * V) q (by omega) (by omega) (by omega) hVcap
      have hZmul : r * Z ≤ 0 := by
        have hm := int_mul_le_mul_nonneg r r Z 0 (by omega) (by omega) (by omega) hZ
        rw [Int.mul_zero] at hm
        exact hm
      have hrq_pos : 0 < r * q := Int.mul_pos (by omega) hq
      -- Clear denominators cleanly into linear atoms (r*Z, r*F, r*Dabs, r*V, r*q, q):
      have ha1 : 10 * r * (Z - F + 3 * Dabs) = 10 * (r * Z) - 10 * (r * F) + 30 * (r * Dabs) := by
        rw [Int.mul_assoc 10 r, Int.mul_add r, Int.mul_sub r, Int.mul_add 10, Int.mul_sub 10]
        have ht : 10 * (r * (3 * Dabs)) = 30 * (r * Dabs) := by
          rw [← Int.mul_assoc r 3 Dabs, Int.mul_comm r 3, Int.mul_assoc 3 r Dabs,
              ← Int.mul_assoc 10 3 (r * Dabs)]
          rfl
        rw [ht]
      have ha2 : 24 * r * V = 24 * (r * V) := Int.mul_assoc 24 r V
      have ha3 : r * (53503 * q) = 53503 * (r * q) := by
        rw [← Int.mul_assoc, Int.mul_comm r 53503, Int.mul_assoc]
      have ha4 : r * (160000 * F) = 160000 * (r * F) := by
        rw [← Int.mul_assoc, Int.mul_comm r 160000, Int.mul_assoc]
      have ha5 : r * (30000 * Dabs) = 30000 * (r * Dabs) := by
        rw [← Int.mul_assoc, Int.mul_comm r 30000, Int.mul_assoc]
      have ha6 : r * (334 * q) = 334 * (r * q) := by
        rw [← Int.mul_assoc, Int.mul_comm r 334, Int.mul_assoc]
      have ha7 : r * (850 * V) = 850 * (r * V) := by
        rw [← Int.mul_assoc, Int.mul_comm r 850, Int.mul_assoc]
      rw [ha1, ha2] at hIneq
      rw [ha3, ha4] at hFmul
      rw [ha5, ha6] at hDmul
      rw [ha7] at hVmul
      -- 2720000 * (Case 1 margin) = 805583 * (r * q) > 0, contradicting hIneq!
      omega
    | inr hC2 =>
      have ⟨hW0, hD0', hA0, hF, hA, hIneq⟩ := hC2
      -- Step 1: Bound A * (30000 * Dabs) <= A * (334 * q)
      have hAD : A * (30000 * Dabs) ≤ A * (334 * q) :=
        int_mul_le_mul_nonneg A A (30000 * Dabs) (334 * q) hA0 (by omega) (by omega) hD3
      -- Step 2: Repaired L475 sign: 300 * W * V >= 0, so -300 * W * V <= 0!
      have hWV : 0 ≤ 3 * (W * V) := m2_repaired_l475_nonneg_term W V hW0 hV0
      -- Step 3: Bound (483 * q + 30000 * D) * (850 * V) <= (483 * q + 30000 * D) * q
      have hqDV : (483 * q + 30000 * D) * (850 * V) ≤ (483 * q + 30000 * D) * q :=
        int_mul_le_mul_nonneg (483 * q + 30000 * D) (483 * q + 30000 * D) (850 * V) q
          (by omega) (by omega) (by omega) hVcap
      -- Step 4: Divide out r > 0 by multiplying hIneq by 3000 and comparing 3000 * (q*q) <= r * (q*q):
      have hqq0 : 0 ≤ q * q := int_sq_nonneg q
      have hrqq : 3000 * (q * q) ≤ r * (q * q) :=
        int_mul_le_mul_nonneg 3000 r (q * q) (q * q) (by omega) hqq0 hr (by omega)
      -- Rewrite hIneq with r factored out on the left:
      have hfac : r * (3000 * (200 * (q * Z) - 200 * (q * F) + 600 * (A * Dabs) +
          (483 * (q * V) + 30000 * (D * V) - 300 * (W * V))) + 1200 * (q * q)) ≥ 0 := by
        have hstep1 : 200 * q * r * (Z - F) = r * (200 * (q * Z) - 200 * (q * F)) := by
          rw [Int.mul_sub, Int.mul_sub]
          have e1 : 200 * q * r * Z = r * (200 * (q * Z)) := by
            rw [Int.mul_assoc 200 q r, Int.mul_comm q r, ← Int.mul_assoc 200 r q,
                Int.mul_comm 200 r, Int.mul_assoc r 200 q, Int.mul_assoc r (200 * q) Z,
                Int.mul_assoc 200 q Z]
          have e2 : 200 * q * r * F = r * (200 * (q * F)) := by
            rw [Int.mul_assoc 200 q r, Int.mul_comm q r, ← Int.mul_assoc 200 r q,
                Int.mul_comm 200 r, Int.mul_assoc r 200 q, Int.mul_assoc r (200 * q) F,
                Int.mul_assoc 200 q F]
          rw [e1, e2]
        have hstep2 : 600 * r * (A * Dabs) = r * (600 * (A * Dabs)) := by
          rw [Int.mul_comm 600 r, Int.mul_assoc r 600 (A * Dabs)]
        have hstep3 : (483 * q + 30000 * D - 300 * W) * r * V =
            r * (483 * (q * V) + 30000 * (D * V) - 300 * (W * V)) := by
          rw [Int.mul_comm (483 * q + 30000 * D - 300 * W) r,
              Int.mul_assoc r (483 * q + 30000 * D - 300 * W) V,
              Int.sub_mul, Int.add_mul, Int.mul_assoc 483, Int.mul_assoc 30000, Int.mul_assoc 300]
        rw [hstep1, hstep2, hstep3, ← Int.mul_add r, ← Int.mul_add r] at hIneq
        rw [Int.mul_add r, ← Int.mul_assoc r 3000, Int.mul_comm r 3000, Int.mul_assoc 3000 r]
        have h1200 : 1200 * q * q = 1200 * (q * q) := Int.mul_assoc 1200 q q
        have h1200r : r * (1200 * (q * q)) = 1200 * (r * (q * q)) := by
          rw [← Int.mul_assoc, Int.mul_comm r 1200, Int.mul_assoc]
        rw [h1200] at hIneq
        rw [h1200r]
        omega
      -- Cancel r > 0!
      have hcore : 0 ≤ 3000 * (200 * (q * Z) - 200 * (q * F) + 600 * (A * Dabs) +
          (483 * (q * V) + 30000 * (D * V) - 300 * (W * V))) + 1200 * (q * q) := by
        have hzero : r * 0 ≤ r * (3000 * (200 * (q * Z) - 200 * (q * F) + 600 * (A * Dabs) +
            (483 * (q * V) + 30000 * (D * V) - 300 * (W * V))) + 1200 * (q * q)) := by
          rw [Int.mul_zero]
          omega
        exact int_le_of_mul_le_mul_pos_left r 0 _ (by omega) hzero
      -- Now multiply hF, hA, hZ by q > 0 so every term is a linear combination of
      -- q*Z, q*F, A*Dabs, q*A, q*V, D*V, W*V, q*q, q*W, q*D!
      have hqZ : q * Z ≤ 0 := by
        have hm := int_mul_le_mul_nonneg q q Z 0 (by omega) (by omega) (by omega) hZ
        rw [Int.mul_zero] at hm
        exact hm
      have hqF : 73 * (q * q) + 4800 * (q * W) + 3000 * (q * D) ≤ 10000 * (q * F) := by
        have hm := int_mul_le_mul_nonneg q q (73 * q + 4800 * W + 3000 * D) (10000 * F)
          (by omega) (by omega) (by omega) hF
        rw [Int.mul_add, Int.mul_add] at hm
        have e1 : q * (73 * q) = 73 * (q * q) := by rw [← Int.mul_assoc, Int.mul_comm q 73, Int.mul_assoc]
        have e2 : q * (4800 * W) = 4800 * (q * W) := by rw [← Int.mul_assoc, Int.mul_comm q 4800, Int.mul_assoc]
        have e3 : q * (3000 * D) = 3000 * (q * D) := by rw [← Int.mul_assoc, Int.mul_comm q 3000, Int.mul_assoc]
        have e4 : q * (10000 * F) = 10000 * (q * F) := by rw [← Int.mul_assoc, Int.mul_comm q 10000, Int.mul_assoc]
        rw [e1, e2, e3, e4] at hm
        exact hm
      have hqA : 100 * (q * A) ≤ 7 * (q * q) + 200 * (q * W) + 300 * (q * D) := by
        have hm := int_mul_le_mul_nonneg q q (100 * A) (7 * q + 200 * W + 300 * D)
          (by omega) (by omega) (by omega) hA
        rw [Int.mul_add, Int.mul_add] at hm
        have e1 : q * (100 * A) = 100 * (q * A) := by rw [← Int.mul_assoc, Int.mul_comm q 100, Int.mul_assoc]
        have e2 : q * (7 * q) = 7 * (q * q) := by rw [← Int.mul_assoc, Int.mul_comm q 7, Int.mul_assoc]
        have e3 : q * (200 * W) = 200 * (q * W) := by rw [← Int.mul_assoc, Int.mul_comm q 200, Int.mul_assoc]
        have e4 : q * (300 * D) = 300 * (q * D) := by rw [← Int.mul_assoc, Int.mul_comm q 300, Int.mul_assoc]
        rw [e1, e2, e3, e4] at hm
        exact hm
      have hAD2 : 30000 * (A * Dabs) ≤ 334 * (q * A) := by
        have e1 : A * (30000 * Dabs) = 30000 * (A * Dabs) := by
          rw [← Int.mul_assoc, Int.mul_comm A 30000, Int.mul_assoc]
        have e2 : A * (334 * q) = 334 * (q * A) := by
          rw [← Int.mul_assoc, Int.mul_comm A 334, Int.mul_assoc, Int.mul_comm A q]
        rw [e1, e2] at hAD
        exact hAD
      have hqDV2 : 850 * (483 * (q * V) + 30000 * (D * V)) ≤ 483 * (q * q) + 30000 * (q * D) := by
        rw [Int.add_mul, Int.add_mul] at hqDV
        have e1 : (483 * q) * (850 * V) = 850 * (483 * (q * V)) := by
          rw [Int.mul_assoc 483 q (850 * V), ← Int.mul_assoc q 850 V, Int.mul_comm q 850,
              Int.mul_assoc 850 q V, ← Int.mul_assoc 483 850 (q * V), Int.mul_comm 483 850,
              Int.mul_assoc 850 483 (q * V)]
        have e2 : (30000 * D) * (850 * V) = 850 * (30000 * (D * V)) := by
          rw [Int.mul_assoc 30000 D (850 * V), ← Int.mul_assoc D 850 V, Int.mul_comm D 850,
              Int.mul_assoc 850 D V, ← Int.mul_assoc 30000 850 (D * V), Int.mul_comm 30000 850,
              Int.mul_assoc 850 30000 (D * V)]
        have e3 : (483 * q) * q = 483 * (q * q) := Int.mul_assoc 483 q q
        have e4 : (30000 * D) * q = 30000 * (q * D) := by
          rw [Int.mul_assoc 30000 D q, Int.mul_comm D q]
        rw [e1, e2, e3, e4] at hqDV
        omega
      have hqW0 : 0 ≤ q * W := Int.mul_nonneg (by omega) hW0
      have hqD0 : 0 ≤ q * D := Int.mul_nonneg (by omega) hD0'
      have hqq_pos : 0 < q * q := Int.mul_pos hq hq
      -- Exact positive margins: w_coeff = 1033/2500 > 0, d_coeff = 1983/85000 > 0, const = 1027/8500000 > 0!
      omega

/-- Exact Case-1 & Case-2 rational-cleared theorem for M2-B (`r >= 1500 => V > 1/1600`,
    repaired L475 sign: `w_coeff = 539/1250 > 0`, `d_coeff = 393/10000 > 0`,
    `const_margin = 1397/16000000 > 0`, Case-1 margin `48719/160000 > 0`). -/
theorem m2_disjoint_band_r1500_gt_1_1600
    (q r Z F A Dabs V W D : Int)
    (hq : 0 < q) (hr : 1500 ≤ r) (hZ : Z ≤ 0)
    (hV0 : 0 ≤ V) (hD0 : 0 ≤ Dabs)
    (hCauchy : 200 * (Dabs * Dabs) ≤ 21 * (V * q))
    (hCases :
      -- Case 1 (m <= 3/10): F >= 53503/160000, |1-2m+3p| <= 1, max(x,y) <= 3/10
      (160000 * F ≥ 53503 * q ∧
       10 * r * (Z - F + 3 * Dabs) + 24 * r * V + 60 * q ≥ 0)
      ∨
      -- Case 2 (3/10 <= m <= 3/5, tau = 100): repaired L475 sign (+3WV >= 0)
      (0 ≤ W ∧ 0 ≤ D ∧ 0 ≤ A ∧
       10000 * F ≥ 73 * q + 4800 * W + 3000 * D ∧
       100 * A ≤ 7 * q + 200 * W + 300 * D ∧
       400 * q * r * (Z - F) + 1200 * r * (A * Dabs) +
         (963 * q + 120000 * D - 600 * W) * r * V + 2400 * q * q ≥ 0)) :
    q < 1600 * V := by
  match Int.decLe (1600 * V) q with
  | isFalse hgt => omega
  | isTrue hVcap =>
    have hD3 : 30000 * Dabs ≤ 244 * q := m2_b_delta_cap q V Dabs hq hD0 hCauchy hVcap
    cases hCases with
    | inl hC1 =>
      have ⟨hF, hIneq⟩ := hC1
      have hqr : 1500 * q ≤ r * q :=
        int_mul_le_mul_nonneg 1500 r q q (by omega) (by omega) hr (by omega)
      have hFmul : r * (53503 * q) ≤ r * (160000 * F) :=
        int_mul_le_mul_nonneg r r (53503 * q) (160000 * F) (by omega) (by omega) (by omega) hF
      have hDmul : r * (30000 * Dabs) ≤ r * (244 * q) :=
        int_mul_le_mul_nonneg r r (30000 * Dabs) (244 * q) (by omega) (by omega) (by omega) hD3
      have hVmul : r * (1600 * V) ≤ r * q :=
        int_mul_le_mul_nonneg r r (1600 * V) q (by omega) (by omega) (by omega) hVcap
      have hZmul : r * Z ≤ 0 := by
        have hm := int_mul_le_mul_nonneg r r Z 0 (by omega) (by omega) (by omega) hZ
        rw [Int.mul_zero] at hm
        exact hm
      have hrq_pos : 0 < r * q := Int.mul_pos (by omega) hq
      have ha1 : 10 * r * (Z - F + 3 * Dabs) = 10 * (r * Z) - 10 * (r * F) + 30 * (r * Dabs) := by
        rw [Int.mul_assoc 10 r, Int.mul_add r, Int.mul_sub r, Int.mul_add 10, Int.mul_sub 10]
        have ht : 10 * (r * (3 * Dabs)) = 30 * (r * Dabs) := by
          rw [← Int.mul_assoc r 3 Dabs, Int.mul_comm r 3, Int.mul_assoc 3 r Dabs,
              ← Int.mul_assoc 10 3 (r * Dabs)]
          rfl
        rw [ht]
      have ha2 : 24 * r * V = 24 * (r * V) := Int.mul_assoc 24 r V
      have ha3 : r * (53503 * q) = 53503 * (r * q) := by
        rw [← Int.mul_assoc, Int.mul_comm r 53503, Int.mul_assoc]
      have ha4 : r * (160000 * F) = 160000 * (r * F) := by
        rw [← Int.mul_assoc, Int.mul_comm r 160000, Int.mul_assoc]
      have ha5 : r * (30000 * Dabs) = 30000 * (r * Dabs) := by
        rw [← Int.mul_assoc, Int.mul_comm r 30000, Int.mul_assoc]
      have ha6 : r * (244 * q) = 244 * (r * q) := by
        rw [← Int.mul_assoc, Int.mul_comm r 244, Int.mul_assoc]
      have ha7 : r * (1600 * V) = 1600 * (r * V) := by
        rw [← Int.mul_assoc, Int.mul_comm r 1600, Int.mul_assoc]
      rw [ha1, ha2] at hIneq
      rw [ha3, ha4] at hFmul
      rw [ha5, ha6] at hDmul
      rw [ha7] at hVmul
      -- 160000 * (Case 1 margin) = 48719 * (r * q) > 0, contradicting hIneq!
      omega
    | inr hC2 =>
      have ⟨hW0, hD0', hA0, hF, hA, hIneq⟩ := hC2
      have hAD : A * (30000 * Dabs) ≤ A * (244 * q) :=
        int_mul_le_mul_nonneg A A (30000 * Dabs) (244 * q) hA0 (by omega) (by omega) hD3
      have hWV : 0 ≤ 3 * (W * V) := m2_repaired_l475_nonneg_term W V hW0 hV0
      have hqDV : (963 * q + 120000 * D) * (1600 * V) ≤ (963 * q + 120000 * D) * q :=
        int_mul_le_mul_nonneg (963 * q + 120000 * D) (963 * q + 120000 * D) (1600 * V) q
          (by omega) (by omega) (by omega) hVcap
      have hqq0 : 0 ≤ q * q := int_sq_nonneg q
      have hrqq : 1500 * (q * q) ≤ r * (q * q) :=
        int_mul_le_mul_nonneg 1500 r (q * q) (q * q) (by omega) hqq0 hr (by omega)
      have hfac : r * (1500 * (400 * (q * Z) - 400 * (q * F) + 1200 * (A * Dabs) +
          (963 * (q * V) + 120000 * (D * V) - 600 * (W * V))) + 2400 * (q * q)) ≥ 0 := by
        have hstep1 : 400 * q * r * (Z - F) = r * (400 * (q * Z) - 400 * (q * F)) := by
          rw [Int.mul_sub, Int.mul_sub]
          have e1 : 400 * q * r * Z = r * (400 * (q * Z)) := by
            rw [Int.mul_assoc 400 q r, Int.mul_comm q r, ← Int.mul_assoc 400 r q,
                Int.mul_comm 400 r, Int.mul_assoc r 400 q, Int.mul_assoc r (400 * q) Z,
                Int.mul_assoc 400 q Z]
          have e2 : 400 * q * r * F = r * (400 * (q * F)) := by
            rw [Int.mul_assoc 400 q r, Int.mul_comm q r, ← Int.mul_assoc 400 r q,
                Int.mul_comm 400 r, Int.mul_assoc r 400 q, Int.mul_assoc r (400 * q) F,
                Int.mul_assoc 400 q F]
          rw [e1, e2]
        have hstep2 : 1200 * r * (A * Dabs) = r * (1200 * (A * Dabs)) := by
          rw [Int.mul_comm 1200 r, Int.mul_assoc r 1200 (A * Dabs)]
        have hstep3 : (963 * q + 120000 * D - 600 * W) * r * V =
            r * (963 * (q * V) + 120000 * (D * V) - 600 * (W * V)) := by
          rw [Int.mul_comm (963 * q + 120000 * D - 600 * W) r,
              Int.mul_assoc r (963 * q + 120000 * D - 600 * W) V,
              Int.sub_mul, Int.add_mul, Int.mul_assoc 963, Int.mul_assoc 120000, Int.mul_assoc 600]
        rw [hstep1, hstep2, hstep3, ← Int.mul_add r, ← Int.mul_add r] at hIneq
        rw [Int.mul_add r, ← Int.mul_assoc r 1500, Int.mul_comm r 1500, Int.mul_assoc 1500 r]
        have h2400 : 2400 * q * q = 2400 * (q * q) := Int.mul_assoc 2400 q q
        have h2400r : r * (2400 * (q * q)) = 2400 * (r * (q * q)) := by
          rw [← Int.mul_assoc, Int.mul_comm r 2400, Int.mul_assoc]
        rw [h2400] at hIneq
        rw [h2400r]
        omega
      have hcore : 0 ≤ 1500 * (400 * (q * Z) - 400 * (q * F) + 1200 * (A * Dabs) +
          (963 * (q * V) + 120000 * (D * V) - 600 * (W * V))) + 2400 * (q * q) := by
        have hzero : r * 0 ≤ r * (1500 * (400 * (q * Z) - 400 * (q * F) + 1200 * (A * Dabs) +
            (963 * (q * V) + 120000 * (D * V) - 600 * (W * V))) + 2400 * (q * q)) := by
          rw [Int.mul_zero]
          omega
        exact int_le_of_mul_le_mul_pos_left r 0 _ (by omega) hzero
      have hqZ : q * Z ≤ 0 := by
        have hm := int_mul_le_mul_nonneg q q Z 0 (by omega) (by omega) (by omega) hZ
        rw [Int.mul_zero] at hm
        exact hm
      have hqF : 73 * (q * q) + 4800 * (q * W) + 3000 * (q * D) ≤ 10000 * (q * F) := by
        have hm := int_mul_le_mul_nonneg q q (73 * q + 4800 * W + 3000 * D) (10000 * F)
          (by omega) (by omega) (by omega) hF
        rw [Int.mul_add, Int.mul_add] at hm
        have e1 : q * (73 * q) = 73 * (q * q) := by rw [← Int.mul_assoc, Int.mul_comm q 73, Int.mul_assoc]
        have e2 : q * (4800 * W) = 4800 * (q * W) := by rw [← Int.mul_assoc, Int.mul_comm q 4800, Int.mul_assoc]
        have e3 : q * (3000 * D) = 3000 * (q * D) := by rw [← Int.mul_assoc, Int.mul_comm q 3000, Int.mul_assoc]
        have e4 : q * (10000 * F) = 10000 * (q * F) := by rw [← Int.mul_assoc, Int.mul_comm q 10000, Int.mul_assoc]
        rw [e1, e2, e3, e4] at hm
        exact hm
      have hqA : 100 * (q * A) ≤ 7 * (q * q) + 200 * (q * W) + 300 * (q * D) := by
        have hm := int_mul_le_mul_nonneg q q (100 * A) (7 * q + 200 * W + 300 * D)
          (by omega) (by omega) (by omega) hA
        rw [Int.mul_add, Int.mul_add] at hm
        have e1 : q * (100 * A) = 100 * (q * A) := by rw [← Int.mul_assoc, Int.mul_comm q 100, Int.mul_assoc]
        have e2 : q * (7 * q) = 7 * (q * q) := by rw [← Int.mul_assoc, Int.mul_comm q 7, Int.mul_assoc]
        have e3 : q * (200 * W) = 200 * (q * W) := by rw [← Int.mul_assoc, Int.mul_comm q 200, Int.mul_assoc]
        have e4 : q * (300 * D) = 300 * (q * D) := by rw [← Int.mul_assoc, Int.mul_comm q 300, Int.mul_assoc]
        rw [e1, e2, e3, e4] at hm
        exact hm
      have hAD2 : 30000 * (A * Dabs) ≤ 244 * (q * A) := by
        have e1 : A * (30000 * Dabs) = 30000 * (A * Dabs) := by
          rw [← Int.mul_assoc, Int.mul_comm A 30000, Int.mul_assoc]
        have e2 : A * (244 * q) = 244 * (q * A) := by
          rw [← Int.mul_assoc, Int.mul_comm A 244, Int.mul_assoc, Int.mul_comm A q]
        rw [e1, e2] at hAD
        exact hAD
      have hqDV2 : 1600 * (963 * (q * V) + 120000 * (D * V)) ≤ 963 * (q * q) + 120000 * (q * D) := by
        rw [Int.add_mul, Int.add_mul] at hqDV
        have e1 : (963 * q) * (1600 * V) = 1600 * (963 * (q * V)) := by
          rw [Int.mul_assoc 963 q (1600 * V), ← Int.mul_assoc q 1600 V, Int.mul_comm q 1600,
              Int.mul_assoc 1600 q V, ← Int.mul_assoc 963 1600 (q * V), Int.mul_comm 963 1600,
              Int.mul_assoc 1600 963 (q * V)]
        have e2 : (120000 * D) * (1600 * V) = 1600 * (120000 * (D * V)) := by
          rw [Int.mul_assoc 120000 D (1600 * V), ← Int.mul_assoc D 1600 V, Int.mul_comm D 1600,
              Int.mul_assoc 1600 D V, ← Int.mul_assoc 120000 1600 (D * V), Int.mul_comm 120000 1600,
              Int.mul_assoc 1600 120000 (D * V)]
        have e3 : (963 * q) * q = 963 * (q * q) := Int.mul_assoc 963 q q
        have e4 : (120000 * D) * q = 120000 * (q * D) := by
          rw [Int.mul_assoc 120000 D q, Int.mul_comm D q]
        rw [e1, e2, e3, e4] at hqDV
        omega
      have hqW0 : 0 ≤ q * W := Int.mul_nonneg (by omega) hW0
      have hqD0 : 0 ≤ q * D := Int.mul_nonneg (by omega) hD0'
      have hqq_pos : 0 < q * q := Int.mul_pos hq hq
      -- Exact positive margins: w_coeff = 539/1250 > 0, d_coeff = 393/10000 > 0, const = 1397/16000000 > 0!
      omega

/-- M2-C exact strictly-positive variance threshold (`r >= 822 => V > 0`) and sharpness at `r = 821`:
    At `V = 0` (hence `Delta = 0`), `Z >= 73/10000 - 6/r = (73 * r - 60000) / (10000 * r) > 0`
    for every `r >= 822`, contradicting `Z <= 0`. -/
theorem m2_disjoint_band_r822_pos (q r Z V Dabs : Int)
    (hq : 0 < q) (hr : 822 ≤ r) (hZ : Z ≤ 0) (hV0 : 0 ≤ V)
    (hCauchy : 200 * (Dabs * Dabs) ≤ 21 * (V * q))
    (hZeroV : V = 0 → Dabs = 0 → 10000 * r * Z ≥ (73 * r - 60000) * q) :
    0 < V := by
  match Int.decLe V 0 with
  | isFalse hpos => omega
  | isTrue hle =>
    have hVeq : V = 0 := by omega
    rw [hVeq, Int.zero_mul] at hCauchy
    have hDsq0 : Dabs * Dabs ≤ 0 := by omega
    have hDsqnn : 0 ≤ Dabs * Dabs := int_sq_nonneg Dabs
    have hDeq : Dabs = 0 := by
      cases Int.le_total 0 Dabs with
      | inl h0 =>
        have hle' := int_le_of_sq_le_sq Dabs 0 h0 (by omega) (by omega)
        omega
      | inr h0 =>
        have hneg : 0 ≤ -Dabs := by omega
        have hsqneg : (-Dabs) * (-Dabs) ≤ 0 * 0 := by
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          omega
        have hle' := int_le_of_sq_le_sq (-Dabs) 0 hneg (by omega) hsqneg
        omega
    have hlow := hZeroV hVeq hDeq
    have hpos_rhs : 0 < (73 * r - 60000) * q := Int.mul_pos (by omega) hq
    have hnonpos_lhs : 10000 * r * Z ≤ 0 := by
      have hm := int_mul_le_mul_nonneg (10000 * r) (10000 * r) Z 0
        (by omega) (by omega) (by omega) hZ
      rw [Int.mul_zero] at hm
      exact hm
    omega

/-- Sharpness of `r >= 822`: `73 * 822 = 60006 > 60000` while `73 * 821 = 59933 < 60000`. -/
theorem m2_r822_sharpness :
    73 * 822 > 60000 ∧ 73 * 821 < 60000 := by
  decide

-- ============================================================================
-- SECTION 3: MONOGRAPH M1b — EXACT `d_edit = 2` ON `M_5` AND `Inc(PG(2,2))`
-- ============================================================================

/-- Formal definition of a valid reflection cut `(tau, side)` on a simple `n`-vertex graph `adj`. -/
structure IsValidReflectionCut (n : Nat) (adj : Nat → Nat → Bool)
    (tau : Nat → Nat) (side : Nat → Bool) : Prop where
  range_ok     : ∀ u, u < n → tau u < n
  invol        : ∀ u, u < n → tau (tau u) = u
  nontrivial   : ∃ u, u < n ∧ tau u ≠ u
  aut_ok       : ∀ u v, u < n → v < n → adj (tau u) (tau v) = adj u v
  no_pair_edge : ∀ u, u < n → tau u ≠ u → adj u (tau u) = false
  opp_side     : ∀ u, u < n → tau u ≠ u → side (tau u) = !(side u)
  no_cross     : ∀ u v, u < n → v < n →
                   tau u ≠ u → tau v ≠ v → side u = true → side v = false →
                   adj u v = false

/-- Constructive isomorphism transport for reflection cuts (justifies exact orbit reduction
    of all 45 1-edits of `M_5` to 5 orbits and all 91 1-edits of `FanoInc` to 3 orbits). -/
theorem isValidRC_iso (n : Nat) (adj1 adj2 : Nat → Nat → Bool)
    (phi psi tau : Nat → Nat) (side : Nat → Bool)
    (hphi_rng : ∀ u, u < n → phi u < n)
    (hpsi_rng : ∀ u, u < n → psi u < n)
    (hphi_psi : ∀ u, u < n → phi (psi u) = u)
    (hpsi_phi : ∀ u, u < n → psi (phi u) = u)
    (hiso : ∀ u v, u < n → v < n → adj2 (phi u) (phi v) = adj1 u v)
    (hrc : IsValidReflectionCut n adj1 tau side) :
    IsValidReflectionCut n adj2 (fun u => phi (tau (psi u))) (fun u => side (psi u)) := by
  refine
    { range_ok := fun u hu => hphi_rng _ (hrc.range_ok _ (hpsi_rng u hu)),
      invol := fun u hu => by
        have h1 := hpsi_rng u hu
        have h2 := hrc.range_ok (psi u) h1
        rw [hpsi_phi _ h2, hrc.invol _ h1, hphi_psi u hu],
      nontrivial := by
        have ⟨u0, hu0, hne⟩ := hrc.nontrivial
        refine ⟨phi u0, hphi_rng u0 hu0, fun heq => hne ?_⟩
        rw [hpsi_phi u0 hu0] at heq
        have h1 := congrArg psi heq
        rw [hpsi_phi _ (hrc.range_ok u0 hu0), hpsi_phi u0 hu0] at h1
        exact h1,
      aut_ok := fun u v hu hv => by
        have hu' := hpsi_rng u hu
        have hv' := hpsi_rng v hv
        rw [hiso _ _ (hrc.range_ok _ hu') (hrc.range_ok _ hv'),
            hrc.aut_ok _ _ hu' hv',
            ← hiso _ _ hu' hv',
            hphi_psi u hu, hphi_psi v hv],
      no_pair_edge := fun u hu hne => by
        have hu' := hpsi_rng u hu
        have hne' : tau (psi u) ≠ psi u := fun heq => by
          apply hne
          rw [heq, hphi_psi u hu]
        have hrew : adj2 u (phi (tau (psi u))) = adj2 (phi (psi u)) (phi (tau (psi u))) := by
          rw [hphi_psi u hu]
        rw [hrew, hiso _ _ hu' (hrc.range_ok _ hu')]
        exact hrc.no_pair_edge _ hu' hne',
      opp_side := fun u hu hne => by
        have hu' := hpsi_rng u hu
        have hne' : tau (psi u) ≠ psi u := fun heq => by
          apply hne
          rw [heq, hphi_psi u hu]
        rw [hpsi_phi _ (hrc.range_ok _ hu')]
        exact hrc.opp_side _ hu' hne',
      no_cross := fun u v hu hv hneu hnev hsu hsv => by
        have hu' := hpsi_rng u hu
        have hv' := hpsi_rng v hv
        have hneu' : tau (psi u) ≠ psi u := fun heq => by
          apply hneu
          rw [heq, hphi_psi u hu]
        have hnev' : tau (psi v) ≠ psi v := fun heq => by
          apply hnev
          rw [heq, hphi_psi v hv]
        have hrew : adj2 u v = adj2 (phi (psi u)) (phi (psi v)) := by
          rw [hphi_psi u hu, hphi_psi v hv]
        rw [hrew, hiso _ _ hu' hv']
        exact hrc.no_cross _ _ hu' hv' hneu' hnev' hsu hsv }

/-- Decidable `Bool` checker for `IsValidReflectionCut n adj tau side`. -/
def checkRCBool (n : Nat) (adj : Nat → Nat → Bool)
    (tau : Nat → Nat) (side : Nat → Bool) : Bool :=
  allBelow n (fun u => decide (tau u < n)) &&
  allBelow n (fun u => tau (tau u) == u) &&
  anyBelow n (fun u => tau u != u) &&
  allBelow n (fun u => allBelow n (fun v => adj (tau u) (tau v) == adj u v)) &&
  allBelow n (fun u => (tau u == u) || !(adj u (tau u))) &&
  allBelow n (fun u => (tau u == u) || (side (tau u) == !(side u))) &&
  allBelow n (fun u => allBelow n (fun v =>
    (tau u == u) || (tau v == v) || !(side u) || side v || !(adj u v)))

/-- Soundness theorem: `checkRCBool = true` implies full `Prop`-level `IsValidReflectionCut`. -/
theorem checkRCBool_sound (n : Nat) (adj : Nat → Nat → Bool)
    (tau : Nat → Nat) (side : Nat → Bool)
    (h : checkRCBool n adj tau side = true) :
    IsValidReflectionCut n adj tau side := by
  unfold checkRCBool at h
  have a6 := Bool.and_eq_true_iff.mp h
  have a5 := Bool.and_eq_true_iff.mp a6.1
  have a4 := Bool.and_eq_true_iff.mp a5.1
  have a3 := Bool.and_eq_true_iff.mp a4.1
  have a2 := Bool.and_eq_true_iff.mp a3.1
  have a1 := Bool.and_eq_true_iff.mp a2.1
  refine
    { range_ok := fun u hu => by
        have hp := allBelow_sound _ n a1.1 u hu
        exact of_decide_eq_true hp,
      invol := fun u hu => by
        have hp := allBelow_sound _ n a1.2 u hu
        exact beq_iff_eq.mp hp,
      nontrivial := by
        have ⟨u, hu, hp⟩ := anyBelow_sound _ n a2.2
        exact ⟨u, hu, bne_iff_ne.mp hp⟩,
      aut_ok := fun u v hu hv => by
        have hp1 := allBelow_sound _ n a3.2 u hu
        have hp2 := allBelow_sound _ n hp1 v hv
        exact beq_iff_eq.mp hp2,
      no_pair_edge := fun u hu hne => by
        have hp := allBelow_sound _ n a4.2 u hu
        have hb : (tau u == u) = false := beq_false_of_ne hne
        rw [hb, Bool.false_or] at hp
        cases hadj : adj u (tau u) with
        | false => rfl
        | true =>
          rw [hadj] at hp
          exact Bool.noConfusion hp,
      opp_side := fun u hu hne => by
        have hp := allBelow_sound _ n a5.2 u hu
        have hb : (tau u == u) = false := beq_false_of_ne hne
        rw [hb, Bool.false_or] at hp
        exact beq_iff_eq.mp hp,
      no_cross := fun u v hu hv hneu hnev hsu hsv => by
        have hp1 := allBelow_sound _ n a6.2 u hu
        have hp2 := allBelow_sound _ n hp1 v hv
        have hbu : (tau u == u) = false := beq_false_of_ne hneu
        have hbv : (tau v == v) = false := beq_false_of_ne hnev
        rw [hbu, hbv, hsu, hsv] at hp2
        cases hadj : adj u v with
        | false => rfl
        | true =>
          rw [hadj] at hp2
          cases hp2 }

-- ----------------------------------------------------------------------------
-- Bitmask graph helpers, automorphism checker, orbit-closure & exhaustive search
-- ----------------------------------------------------------------------------

/-- Edge predicate from an adjacency bitmask list. -/
def adjFn (adj : List Nat) (u v : Nat) : Bool :=
  bitAt (listGet adj u) v

/-- Toggle undirected edge `{a, b}` in a bitmask adjacency list. -/
def toggleEdgeAux (a b : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | idx, row :: rest =>
    let row1 := if idx == a then Nat.xor row (Nat.shiftLeft 1 b) else row
    let row2 := if idx == b then Nat.xor row1 (Nat.shiftLeft 1 a) else row1
    row2 :: toggleEdgeAux a b (idx + 1) rest

def toggleEdge (adj : List Nat) (a b : Nat) : List Nat :=
  toggleEdgeAux a b 0 adj

/-- Check that `perm` is a valid graph automorphism of `(n, adj)` with explicit inverse `inv`. -/
def isAutWithInv (n : Nat) (adj perm inv : List Nat) : Bool :=
  allBelow n (fun u =>
    decide (listGet perm u < n) &&
    decide (listGet inv u < n) &&
    (listGet perm (listGet inv u) == u) &&
    (listGet inv (listGet perm u) == u)) &&
  allBelow n (fun u => allBelow n (fun v =>
    adjFn adj (listGet perm u) (listGet perm v) == adjFn adj u v))

/-- Update list entry at index `idx` to `val`. -/
def listSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, k + 1, val => x :: listSet xs k val

/-- Set `(min u v, max u v)` to `true` in a row-wise `List (List Bool)` matrix (no `Nat.bitwise`). -/
def listSetBool : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, k + 1, val => x :: listSetBool xs k val

def listGetBool : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetBool xs k

def listGetRow : List (List Bool) → Nat → List Bool
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetRow xs k

def listSetRow : List (List Bool) → Nat → List Bool → List (List Bool)
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, k + 1, val => x :: listSetRow xs k val

def pairSetAdd (mask : List (List Bool)) (u v : Nat) : List (List Bool) :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  let rowA := listGetRow mask a
  if listGetBool rowA b then mask
  else listSetRow mask a (listSetBool rowA b true)

/-- Initial row-wise pair mask from a list of orbit representatives. -/
def initPairMask (n : Nat) : List (Nat × Nat) → List (List Bool)
  | [] => List.replicate n (List.replicate n false)
  | (u, v) :: rest => pairSetAdd (initPairMask n rest) u v

/-- Collect mapped pairs `(a, c)` with `a < c` that are not yet set in `orig`. -/
def collectRowNewPairs (g : List Nat) (orig : List (List Bool)) (u : Nat) :
    Nat → List Bool → List (Nat × Nat)
  | _, [] => []
  | v, b :: bs =>
    let rest := collectRowNewPairs g orig u (v + 1) bs
    if b && decide (u < v) then
      let gu := listGet g u
      let gv := listGet g v
      let a := if gu < gv then gu else gv
      let c := if gu < gv then gv else gu
      if listGetBool (listGetRow orig a) c then rest else (a, c) :: rest
    else rest

def collectNewMappedPairs (g : List Nat) (orig : List (List Bool)) :
    Nat → List (List Bool) → List (Nat × Nat)
  | _, [] => []
  | u, r :: rs => collectRowNewPairs g orig u 0 r ++ collectNewMappedPairs g orig (u + 1) rs

def applyPairsMask : List (List Bool) → List (Nat × Nat) → List (List Bool)
  | mask, [] => mask
  | mask, (a, c) :: rest => applyPairsMask (pairSetAdd mask a c) rest

/-- Apply one generator `g` to all pairs currently set in `mask`. -/
def applyGenStep (_n : Nat) (g : List Nat) (mask : List (List Bool)) : List (List Bool) :=
  applyPairsMask mask (collectNewMappedPairs g mask 0 mask)

/-- Apply a list of generators for `rounds` iterations. -/
def applyAllGens (n : Nat) : List (List Nat) → List (List Bool) → List (List Bool)
  | [], m => m
  | g :: gs, m => applyAllGens n gs (applyGenStep n g m)

def closeOrbits (n : Nat) (gens : List (List Nat)) : Nat → List (List Bool) → List (List Bool)
  | 0, mask => mask
  | r + 1, mask => closeOrbits n gens r (applyAllGens n gens mask)

/-- Check that every unordered pair `0 <= u < v < n` is covered in `mask`. -/
def allPairsCovered (n : Nat) (mask : List (List Bool)) : Bool :=
  allBelow n (fun u =>
    let rowU := listGetRow mask u
    allBelow n (fun v => !(decide (u < v)) || listGetBool rowU v))

/-- Smallest index `k < n` with bit `k` set in `mask`. -/
def firstSetBit (n mask : Nat) : Nat :=
  let rec go (k : Nat) : Nat :=
    match k with
    | 0 => n
    | k' + 1 =>
      let idx := n - (k' + 1)
      if bitAt mask idx then idx else go k'
  go n

/-- Check consistency of fixing `u` (`tau u = u`) against existing moved pairs in `leftMask`. -/
def fixConsistent (n : Nat) (adj tau : List Nat) (leftMask u : Nat) : Bool :=
  let rowU := listGet adj u
  allBelow n (fun a =>
    !(bitAt leftMask a) || (bitAt rowU a == bitAt rowU (listGet tau a)))

/-- Check consistency of pairing `u <-> v` against `fixedMask` and existing moved pairs in `leftMask`. -/
def pairConsistent (n : Nat) (adj tau : List Nat) (fixedMask leftMask u v : Nat) : Bool :=
  let rowU := listGet adj u
  let rowV := listGet adj v
  (Nat.land rowU fixedMask == Nat.land rowV fixedMask) &&
  allBelow n (fun a =>
    if bitAt leftMask a then
      let b := listGet tau a
      (bitAt rowU a == bitAt rowV b) && (bitAt rowU b == bitAt rowV a)
    else true)

/-- Helper to iterate `v = 0..n-1` structurally without mutual `let rec`. -/
def anyNatBelowAux (n : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f (n - (k + 1)) || anyNatBelowAux n k f

/-- Exact structurally-terminating reflection-cut search (`rem` decreases strictly from `n` to `0`,
    and every branch removes at least 1 unassigned vertex, so `unassigned == 0` is always reached). -/
def searchRC (n : Nat) (adj degs : List Nat) :
    Nat → Nat → Nat → Nat → Nat → List Nat → Bool → Bool
  | 0, unassigned, _, _, _, _, moved => (unassigned == 0) && moved
  | rem + 1, unassigned, fixedMask, leftMask, rightMask, tau, moved =>
    if unassigned == 0 then moved
    else
      let u := firstSetBit n unassigned
      let bitU := Nat.shiftLeft 1 u
      let un1 := Nat.xor unassigned bitU
      -- Branch 1: fix u (tau u = u)
      let tryFix :=
        if fixConsistent n adj tau leftMask u then
          searchRC n adj degs rem un1 (Nat.lor fixedMask bitU) leftMask rightMask
            (listSet tau u u) moved
        else false
      if tryFix then true
      else
        -- Branch 2: pair u with unassigned v > u of equal degree and non-adjacent
        let degU := listGet degs u
        let rowU := listGet adj u
        anyNatBelowAux n n fun v =>
          if decide (u < v) && bitAt unassigned v && (listGet degs v == degU) && !(bitAt rowU v) then
            if pairConsistent n adj tau fixedMask leftMask u v then
              let rowV := listGet adj v
              let un2 := Nat.xor un1 (Nat.shiftLeft 1 v)
              let tau2 := listSet (listSet tau u v) v u
              let bitV := Nat.shiftLeft 1 v
              -- Orientation A: u in L, v in R
              let oriA :=
                if (Nat.land rowU rightMask == 0) && (Nat.land rowV leftMask == 0) then
                  searchRC n adj degs rem un2 fixedMask
                    (Nat.lor leftMask bitU) (Nat.lor rightMask bitV) tau2 true
                else false
              if oriA then true
              else
                -- Orientation B: u in R, v in L (needed once a first pair broke L<->R symmetry)
                if moved && (Nat.land rowU leftMask == 0) && (Nat.land rowV rightMask == 0) then
                  searchRC n adj degs rem un2 fixedMask
                    (Nat.lor leftMask bitV) (Nat.lor rightMask bitU) tau2 true
                else false
            else false
          else false

/-- Top-level decidable reflection-cut search on an `n`-vertex bitmask graph. -/
def hasRCBool (n : Nat) (adj : List Nat) : Bool :=
  let degs := adj.map pop14
  let initTau := List.replicate n 0
  searchRC n adj degs n (Nat.shiftLeft 1 n - 1) 0 0 0 initTau false

-- ----------------------------------------------------------------------------
-- 3A. `M_5 = K_{5,5} \ C_{10}` (10 vertices, 5 pair orbits, exact `d_edit = 2`)
-- ----------------------------------------------------------------------------

/-- Bitmask adjacency list of `M_5 = K_{5,5} \ C_{10}` (parts `{0..4}`, `{5..9}`). -/
def m5Adj : List Nat := [896, 800, 608, 224, 448, 14, 28, 25, 19, 7]

def m5Rot    : List Nat := [1, 2, 3, 4, 0, 6, 7, 8, 9, 5]
def m5RotInv : List Nat := [4, 0, 1, 2, 3, 9, 5, 6, 7, 8]
def m5Ref    : List Nat := [4, 3, 2, 1, 0, 5, 9, 8, 7, 6]
def m5Swp    : List Nat := [5, 9, 8, 7, 6, 0, 4, 3, 2, 1]

/-- The 3 generators `m5Rot`, `m5Ref`, `m5Swp` are valid automorphisms of `M_5` and
    their orbit closure in 3 rounds covers all 45 unordered pairs from the 5 orbit reps
    `[(0,1), (0,2), (0,5), (0,7), (0,8)]`. -/
theorem m5_aut_and_5_orbits_cover_45 :
    isAutWithInv 10 m5Adj m5Rot m5RotInv = true ∧
    isAutWithInv 10 m5Adj m5Ref m5Ref = true ∧
    isAutWithInv 10 m5Adj m5Swp m5Swp = true ∧
    allPairsCovered 10
      (closeOrbits 10 [m5Rot, m5Ref, m5Swp] 3
        (initPairMask 10 [(0, 1), (0, 2), (0, 5), (0, 7), (0, 8)])) = true := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h0 : initPairMask 10 [(0, 1), (0, 2), (0, 5), (0, 7), (0, 8)] = [[false, true, true, false, false, true, false, true, true, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs1 : applyGenStep 10 m5Rot [[false, true, true, false, false, true, false, true, true, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, false, false, true, false, true, true, false], [false, false, true, true, false, false, true, false, true, true], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs2 : applyGenStep 10 m5Ref [[false, true, true, false, false, true, false, true, true, false], [false, false, true, true, false, false, true, false, true, true], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, false, false, true, false, true, true, false], [false, false, true, true, false, false, true, false, true, true], [false, false, false, true, true, false, false, false, false, false], [false, false, false, false, true, false, true, true, false, true], [false, false, false, false, false, true, false, true, true, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs3 : applyGenStep 10 m5Swp [[false, true, true, false, false, true, false, true, true, false], [false, false, true, true, false, false, true, false, true, true], [false, false, false, true, true, false, false, false, false, false], [false, false, false, false, true, false, true, true, false, true], [false, false, false, false, false, true, false, true, true, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, false, false, true, true, true, true, false], [false, false, true, true, false, false, true, true, true, true], [false, false, false, true, true, true, true, false, false, true], [false, false, false, false, true, true, true, true, false, true], [false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, false], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs4 : applyGenStep 10 m5Rot [[false, true, true, false, false, true, true, true, true, false], [false, false, true, true, false, false, true, true, true, true], [false, false, false, true, true, true, true, false, false, true], [false, false, false, false, true, true, true, true, false, true], [false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, false], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, false, false, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, false, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, false, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs5 : applyGenStep 10 m5Ref [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, false, false, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, false, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, false, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs6 : applyGenStep 10 m5Swp [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs7 : applyGenStep 10 m5Rot [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs8 : applyGenStep 10 m5Ref [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs9 : applyGenStep 10 m5Swp [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false]] := by decide

  simp only [closeOrbits, applyAllGens, h0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
  decide

/-- Exhaustive decidable verification that `M_5` and all 5 1-edit orbit representatives
    admit ZERO reflection cuts (`d_edit(M_5) >= 2`). -/
theorem m5_zero_and_1edit_no_rc :
    hasRCBool 10 m5Adj = false ∧
    hasRCBool 10 (toggleEdge m5Adj 0 1) = false ∧
    hasRCBool 10 (toggleEdge m5Adj 0 2) = false ∧
    hasRCBool 10 (toggleEdge m5Adj 0 5) = false ∧
    hasRCBool 10 (toggleEdge m5Adj 0 7) = false ∧
    hasRCBool 10 (toggleEdge m5Adj 0 8) = false := by
  decide

/-- Explicit 2-edit graph `M_5 ^ {(0,5), (0,8)}` with valid non-twin reflection cut
    `tau = (2,1,0,3,4,5,7,6,8,9)`, `L = {0, 7}`, `R = {2, 6}`, `F = {1,3,4,5,8,9}`. -/
def m5TwoEditAdj : List Nat := toggleEdge (toggleEdge m5Adj 0 5) 0 8
def m5TwoEditTau : List Nat := [2, 1, 0, 3, 4, 5, 7, 6, 8, 9]
def m5TwoEditSide (u : Nat) : Bool := (u == 0) || (u == 7)

/-- Full `Prop`-level certification of the 2-edit reflection cut on `M_5` (`d_edit(M_5) <= 2`). -/
theorem m5_two_edit_witness_valid :
    IsValidReflectionCut 10 (adjFn m5TwoEditAdj) (listGet m5TwoEditTau) m5TwoEditSide :=
  checkRCBool_sound 10 (adjFn m5TwoEditAdj) (listGet m5TwoEditTau) m5TwoEditSide (by decide)

-- ----------------------------------------------------------------------------
-- 3B. `FanoInc = Inc(PG(2,2))` (Heawood 14-vertex graph, 3 pair orbits, `d_edit = 2`)
-- ----------------------------------------------------------------------------

/-- Bitmask adjacency list of the 14-vertex Fano incidence graph `Inc(PG(2,2))`
    (points `0..6`, lines `7..13` with cyclic incidence `{j, j+1, j+3} mod 7`). -/
def fanoAdj : List Nat :=
  [10368, 4480, 8960, 1664, 3328, 6656, 13312, 11, 22, 44, 88, 49, 98, 69]

def fanoCyc    : List Nat := [1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7]
def fanoCycInv : List Nat := [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12]
def fanoSwp    : List Nat := [1, 0, 2, 3, 6, 5, 4, 7, 13, 9, 10, 12, 11, 8]
def fanoDual   : List Nat := [7, 13, 12, 11, 10, 9, 8, 0, 6, 5, 4, 3, 2, 1]

/-- The 3 generators `fanoCyc`, `fanoSwp`, `fanoDual` are valid automorphisms of `FanoInc`
    (generating all 336 elements of `Aut(FanoInc)`) and their 6-round orbit closure covers
    all 91 unordered pairs from the 3 orbit reps `[(0,1), (0,7), (0,9)]`. -/
theorem fano_aut_and_3_orbits_cover_91 :
    isAutWithInv 14 fanoAdj fanoCyc fanoCycInv = true ∧
    isAutWithInv 14 fanoAdj fanoSwp fanoSwp = true ∧
    isAutWithInv 14 fanoAdj fanoDual fanoDual = true ∧
    allPairsCovered 14
      (closeOrbits 14 [fanoCyc, fanoSwp, fanoDual] 6
        (initPairMask 14 [(0, 1), (0, 7), (0, 9)])) = true := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h0 : initPairMask 14 [(0, 1), (0, 7), (0, 9)] = [[false, true, false, false, false, false, false, true, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs1 : applyGenStep 14 fanoCyc [[false, true, false, false, false, false, false, true, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, false, false, false, false, false, true, false, true, false, false, false, false], [false, false, true, false, false, false, false, false, true, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs2 : applyGenStep 14 fanoSwp [[false, true, false, false, false, false, false, true, false, true, false, false, false, false], [false, false, true, false, false, false, false, false, true, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, false, false, false, false, true, false, true, true, false, false, true], [false, false, true, false, false, false, false, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs3 : applyGenStep 14 fanoDual [[false, true, true, false, false, false, false, true, false, true, true, false, false, true], [false, false, true, false, false, false, false, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, false, false, false, false, true, false, true, true, false, false, true], [false, false, true, false, false, false, false, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs4 : applyGenStep 14 fanoCyc [[false, true, true, false, false, false, false, true, false, true, true, false, false, true], [false, false, true, false, false, false, false, true, true, true, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, false, false, false, false, true, false, true, true, false, false, true], [false, false, true, true, false, false, false, true, true, true, true, true, false, false], [false, false, false, true, false, false, false, false, true, true, true, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs5 : applyGenStep 14 fanoSwp [[false, true, true, false, false, false, false, true, false, true, true, false, false, true], [false, false, true, true, false, false, false, true, true, true, true, true, false, false], [false, false, false, true, false, false, false, false, true, true, true, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, false, false, false, true, false, true, true, false, true, true], [false, false, true, true, false, false, false, true, true, true, true, true, false, false], [false, false, false, true, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs6 : applyGenStep 14 fanoDual [[false, true, true, true, false, false, false, true, false, true, true, false, true, true], [false, false, true, true, false, false, false, true, true, true, true, true, false, false], [false, false, false, true, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, true, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, false, false, true, true, true, true, true, false, true, true], [false, false, true, true, false, false, true, true, true, true, true, true, true, false], [false, false, false, true, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, true, true, false, true, true], [false, false, false, false, false, false, false, false, true, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs7 : applyGenStep 14 fanoCyc [[false, true, true, true, false, false, true, true, true, true, true, false, true, true], [false, false, true, true, false, false, true, true, true, true, true, true, true, false], [false, false, false, true, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, true, true, false, true, true], [false, false, false, false, false, false, false, false, true, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, true, false, false, true, true], [false, false, false, false, false, false, false, true, true, true, true, false, true, true], [false, false, false, false, false, false, false, false, true, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs8 : applyGenStep 14 fanoSwp [[false, true, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, false, false, true, true, true, true, true, true, true], [false, false, false, false, true, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, false, false, false, true, true], [false, false, false, false, false, false, false, true, true, true, false, false, true, true], [false, false, false, false, false, false, false, true, true, true, true, false, true, true], [false, false, false, false, false, false, false, false, true, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, false, true, true, true, true, true, true, true, true], [false, false, false, false, true, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, false, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs9 : applyGenStep 14 fanoDual [[false, true, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, true, true, true, false, true, true, true, true, true, true, true, true], [false, false, false, true, true, false, true, true, true, true, true, true, true, true], [false, false, false, false, true, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, false, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs10 : applyGenStep 14 fanoCyc [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs11 : applyGenStep 14 fanoSwp [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs12 : applyGenStep 14 fanoDual [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs13 : applyGenStep 14 fanoCyc [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs14 : applyGenStep 14 fanoSwp [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs15 : applyGenStep 14 fanoDual [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs16 : applyGenStep 14 fanoCyc [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs17 : applyGenStep 14 fanoSwp [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  have hs18 : applyGenStep 14 fanoDual [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] = [[false, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, true, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, true, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, true, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, true, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, true, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, true, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, true, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, true, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, true, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false]] := by decide
  simp only [closeOrbits, applyAllGens, h0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18]
  decide

/-- Exhaustive decidable verification that `FanoInc` and all 3 1-edit orbit representatives
    admit ZERO reflection cuts (`d_edit(FanoInc) >= 2`). -/
theorem fano_zero_and_1edit_no_rc :
    hasRCBool 14 fanoAdj = false ∧
    hasRCBool 14 (toggleEdge fanoAdj 0 1) = false ∧
    hasRCBool 14 (toggleEdge fanoAdj 0 7) = false ∧
    hasRCBool 14 (toggleEdge fanoAdj 0 9) = false := by
  decide

/-- Explicit 2-edit graph `FanoInc ^ {(0,7), (2,8)}` (removing two symmetric incidence edges)
    with valid reflection cut `tau = (2,1,0,4,3,5,6,8,7,11,10,9,12,13)`,
    `L = {0,4,8,11}`, `R = {2,3,7,9}`, `F = {1,5,6,10,12,13}`. -/
def fanoTwoEditAdj : List Nat := toggleEdge (toggleEdge fanoAdj 0 7) 2 8
def fanoTwoEditTau : List Nat := [2, 1, 0, 4, 3, 5, 6, 8, 7, 11, 10, 9, 12, 13]
def fanoTwoEditSide (u : Nat) : Bool := (u == 0) || (u == 4) || (u == 8) || (u == 11)

/-- Full `Prop`-level certification of the 2-edit reflection cut on `FanoInc` (`d_edit(FanoInc) <= 2`). -/
theorem fano_two_edit_witness_valid :
    IsValidReflectionCut 14 (adjFn fanoTwoEditAdj) (listGet fanoTwoEditTau) fanoTwoEditSide :=
  checkRCBool_sound 14 (adjFn fanoTwoEditAdj) (listGet fanoTwoEditTau) fanoTwoEditSide (by decide)

-- ----------------------------------------------------------------------------
-- 3C. Disconnected-`H` Boundary Witness: `K_{4,4} \ (C_4 + C_4)` (`d_edit = 0`)
-- ----------------------------------------------------------------------------

/-- Bitmask adjacency list of `K_{4,4} \ (C_4 + C_4)` (`K_{2,2} + K_{2,2}`, 8 vertices). -/
def k44Minus2C4Adj : List Nat := [192, 192, 48, 48, 12, 12, 3, 3]
def k44Tau : List Nat := [2, 3, 0, 1, 6, 7, 4, 5]
def k44Side (u : Nat) : Bool := (u == 0) || (u == 1) || (u == 6) || (u == 7)

/-- Full `Prop`-level certification that disconnected `K_{4,4} \ (C_4 + C_4)` admits an
    immediate 0-edit reflection cut swapping its two `K_{2,2}` components (explaining why
    M1b's recognition theorem requires connected `H`). -/
theorem k44_minus_2c4_has_rc :
    IsValidReflectionCut 8 (adjFn k44Minus2C4Adj) (listGet k44Tau) k44Side :=
  checkRCBool_sound 8 (adjFn k44Minus2C4Adj) (listGet k44Tau) k44Side (by decide)

end M3M2M1bWave10Core

-- ============================================================================
-- AXIOM AUDIT (confirming zero Classical.choice, zero propext, zero sorryAx)
-- ============================================================================
#print axioms M3M2M1bWave10Core.int_sq_nonneg
#print axioms M3M2M1bWave10Core.int_mul_le_mul_nonneg
#print axioms M3M2M1bWave10Core.int_le_of_mul_le_mul_pos_left
#print axioms M3M2M1bWave10Core.int_le_of_sq_le_sq
#print axioms M3M2M1bWave10Core.allBelow_sound
#print axioms M3M2M1bWave10Core.anyBelow_sound
#print axioms M3M2M1bWave10Core.m3_nat_mul_sub_shift
#print axioms M3M2M1bWave10Core.m3_degsum_bound_ge25
#print axioms M3M2M1bWave10Core.m3_anchor_ge25_pos_from_113
#print axioms M3M2M1bWave10Core.m3_degsum_bound_ge26
#print axioms M3M2M1bWave10Core.m3_anchor_ge26_ge2_from_118
#print axioms M3M2M1bWave10Core.m3_adversarial_tie_at_112_plus_e
#print axioms M3M2M1bWave10Core.m3_hoffman_anchor_ge25
#print axioms M3M2M1bWave10Core.m3_hoffman_anchor_ge26
#print axioms M3M2M1bWave10Core.m3_counterexample_n114_zero_ge26
#print axioms M3M2M1bWave10Core.m3_adversarial_corruption_threshold
#print axioms M3M2M1bWave10Core.m3_q8_eml_squared_implies_54
#print axioms M3M2M1bWave10Core.m3_q8_window_44_54
#print axioms M3M2M1bWave10Core.m2_repaired_l475_nonneg_term
#print axioms M3M2M1bWave10Core.m2_a_delta_cap
#print axioms M3M2M1bWave10Core.m2_b_delta_cap
#print axioms M3M2M1bWave10Core.m2_cauchy_poly_bound
#print axioms M3M2M1bWave10Core.m2_young_sqrt_free
#print axioms M3M2M1bWave10Core.m2_disjoint_band_r3000_gt_1_850
#print axioms M3M2M1bWave10Core.m2_disjoint_band_r1500_gt_1_1600
#print axioms M3M2M1bWave10Core.m2_disjoint_band_r822_pos
#print axioms M3M2M1bWave10Core.m2_r822_sharpness
#print axioms M3M2M1bWave10Core.isValidRC_iso
#print axioms M3M2M1bWave10Core.checkRCBool_sound
#print axioms M3M2M1bWave10Core.m5_aut_and_5_orbits_cover_45
#print axioms M3M2M1bWave10Core.m5_zero_and_1edit_no_rc
#print axioms M3M2M1bWave10Core.m5_two_edit_witness_valid
#print axioms M3M2M1bWave10Core.fano_aut_and_3_orbits_cover_91
#print axioms M3M2M1bWave10Core.fano_zero_and_1edit_no_rc
#print axioms M3M2M1bWave10Core.fano_two_edit_witness_valid
#print axioms M3M2M1bWave10Core.k44_minus_2c4_has_rc
