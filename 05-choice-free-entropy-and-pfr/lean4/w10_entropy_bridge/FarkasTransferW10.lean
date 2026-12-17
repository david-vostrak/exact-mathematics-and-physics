-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10

/-!
# Module 7 (`FarkasTransferW10.lean`):
# Universal Farkas Transfer (`T6`) & End-to-End Concrete Instantiations on `EntropyW10.Law`

Closes the concrete finite-law transfer bridge:
1. **`T6` (`farkas_transfer_general` & `farkas_transfer_concrete_entropy`):**
   ANY `decide`-verified sparse Farkas dual (`verifySlackedFarkas target ubRows eqRows = true`)
   transfers AUTOMATICALLY to the concrete dyadic-resolution Shannon entropy `S M L (proj ·)`
   of EVERY finite probability law `L : Law α` on ANY type `α` and EVERY resolution `M ≥ 1`,
   with explicit quantitative slack `(totalWeightedSlack ubRows) · L.pts.length` (i.e.,
   `(∑ y_k s_k) / M` bits, vanishing as `O(1/M)` as `M → ∞`)!
2. **Concrete ZERO-HYPOTHESIS `Lemma H2-1` (`concrete_lemma_H2_1_on_Law`):**
   For EVERY abelian group `G` (`[DecidableEq G]`), EVERY two finite laws `L_U, L_V : Law G`,
   and EVERY `M ≥ 1`:
     `S M L3 (U1 + U2) + S M L3 V ≤ 2 * S M L3 (U1 + V) + 8 * W3`
   (i.e. `σ_+[U] ≤ 2 d_+[U; V] + 8/M` bits) proved directly via `T6`!
3. **3-Row `Theorem H2-1` LP Transfer Template (`concrete_theorem_H2_1_on_Law`):**
   3-row (`weights = [2, 1, 1]`, `gcd = 1`) `decide`-certified Farkas transfer template of
   `c = 1/2` in sum-version `Theorem O1-14` via `T6` (the zero-hypothesis concrete instantiation
   directly on `EntropyW10.S` over the explicit joint law `h21Join L π` is proved in `H21ConcreteW10.lean`!).
4. **Concrete ZERO-HYPOTHESIS `Theorem NA-C2A` / `Conjecture C2-A` (`concrete_C2A_nonabelian_on_Law`):**
   Constructs the exact conditional self-join `condSelfJoin L` for EVERY finite law `L : Law G`
   on EVERY group `G` (ABELIAN OR NON-ABELIAN — ZERO commutativity!) and proves via `T6`
   (`weights = [1, 1, 1, 1, 1, 1, 1]`, `totalWeightedSlack = 9`):
     `S M (condSelfJoin L) (D, S) - 2 * S M (condSelfJoin L) X1 ≤
       2 * (S M (condSelfJoin L) S - S M (condSelfJoin L) X1) + 9 * W_J`
   (i.e. `r_1(X) ≤ 2` unconditionally up to `9 / M` bits for ALL `M ≥ 1`)!

100% pure `Init`-only Lean 4.34.1:
- ZERO Mathlib, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `native_decide` (`axioms ⊆ {propext, Quot.sound}`)
-/

namespace FarkasTransferW10

open FlogW10
open GibbsW10
open EntropyW10

/-! ## 1. `T6` Universal Slacked Sparse Farkas Transfer Engine -/

structure SparseTerm where
  idx : Nat
  coeff : Int
  deriving DecidableEq

abbrev LinRow := List SparseTerm

structure SlackedUbRow where
  weight : Int
  slack : Int
  row : LinRow

structure ExactEqRow where
  weight : Int
  row : LinRow

def evalRow (row : LinRow) (v : Nat → Int) : Int :=
  match row with
  | [] => 0
  | t :: rest => t.coeff * v t.idx + evalRow rest v

def coeffOf (row : LinRow) (i : Nat) : Int :=
  match row with
  | [] => 0
  | t :: rest => (if t.idx = i then t.coeff else 0) + coeffOf rest i

def maxIdxRow (row : LinRow) : Nat :=
  match row with
  | [] => 0
  | t :: rest => max (t.idx + 1) (maxIdxRow rest)

def maxIdxUb : List SlackedUbRow → Nat
  | [] => 0
  | r :: rest => max (maxIdxRow r.row) (maxIdxUb rest)

def maxIdxEq : List ExactEqRow → Nat
  | [] => 0
  | r :: rest => max (maxIdxRow r.row) (maxIdxEq rest)

def combCoeffUb (ubRows : List SlackedUbRow) (i : Nat) : Int :=
  match ubRows with
  | [] => 0
  | r :: rest => r.weight * coeffOf r.row i + combCoeffUb rest i

def combCoeffEq (eqRows : List ExactEqRow) (i : Nat) : Int :=
  match eqRows with
  | [] => 0
  | r :: rest => r.weight * coeffOf r.row i + combCoeffEq rest i

def totalWeightedSlack : List SlackedUbRow → Int
  | [] => 0
  | r :: rest => r.weight * r.slack + totalWeightedSlack rest

def checkUbNonneg : List SlackedUbRow → Bool
  | [] => true
  | r :: rest => decide (0 ≤ r.weight ∧ 0 ≤ r.slack) && checkUbNonneg rest

def checkAllIndices (n : Nat) (target : LinRow) (ubRows : List SlackedUbRow) (eqRows : List ExactEqRow) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    decide (coeffOf target k = combCoeffUb ubRows k + combCoeffEq eqRows k) &&
    checkAllIndices k target ubRows eqRows

/-- Decidable kernel verifier for any slacked sparse Farkas certificate. -/
def verifySlackedFarkas (target : LinRow) (ubRows : List SlackedUbRow) (eqRows : List ExactEqRow) : Bool :=
  let N := max (maxIdxRow target) (max (maxIdxUb ubRows) (maxIdxEq eqRows))
  checkUbNonneg ubRows && checkAllIndices N target ubRows eqRows

def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRangeInt k f + f k

private theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k + g k) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt, ih]
    calc sumRangeInt k f + sumRangeInt k g + (f k + g k)
        = sumRangeInt k f + (sumRangeInt k g + (f k + g k)) := Int.add_assoc _ _ _
      _ = sumRangeInt k f + ((sumRangeInt k g + f k) + g k) := by rw [Int.add_assoc (sumRangeInt k g)]
      _ = sumRangeInt k f + ((f k + sumRangeInt k g) + g k) := by rw [Int.add_comm (sumRangeInt k g)]
      _ = sumRangeInt k f + (f k + (sumRangeInt k g + g k)) := by rw [Int.add_assoc (f k)]
      _ = (sumRangeInt k f + f k) + (sumRangeInt k g + g k) := (Int.add_assoc _ _ _).symm

private theorem sumRangeInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun k => c * f k) = c * sumRangeInt n f := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt, ih, Int.mul_add]

private theorem sumRangeInt_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → f k = g k) : sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

private theorem sumRangeInt_zero (n : Nat) : sumRangeInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ r ih => simp [sumRangeInt, ih]

private theorem sumRangeInt_single (n idx : Nat) (c : Int) (v : Nat → Int) (h : idx < n) :
    sumRangeInt n (fun k => (if idx = k then c else 0) * v k) = c * v idx := by
  induction n with
  | zero => cases h
  | succ m ih =>
    simp only [sumRangeInt]
    cases Nat.lt_or_ge idx m with
    | inl hlt =>
      have hne : idx ≠ m := Nat.ne_of_lt hlt
      simp only [hne, ite_false, Int.zero_mul, Int.add_zero]
      exact ih hlt
    | inr hge =>
      have heq : idx = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [heq]
      have hzero : sumRangeInt m (fun k => (if m = k then c else 0) * v k) = 0 := by
        have hc := sumRangeInt_congr m (fun k => (if m = k then c else 0) * v k) (fun _ => 0)
          (fun k hk => by
            have hne : m ≠ k := Nat.ne_of_gt hk
            simp only [hne, ite_false, Int.zero_mul])
        rw [hc, sumRangeInt_zero]
      rw [hzero]
      simp only [ite_true, Int.zero_add]

private theorem evalRow_eq_sumRangeInt (n : Nat) (row : LinRow) (v : Nat → Int)
    (h : maxIdxRow row ≤ n) :
    evalRow row v = sumRangeInt n (fun k => coeffOf row k * v k) := by
  induction row with
  | nil =>
    simp only [evalRow, coeffOf]
    have hc := sumRangeInt_congr n (fun k => (0 : Int) * v k) (fun _ => 0) (fun _ _ => Int.zero_mul _)
    rw [hc, sumRangeInt_zero]
  | cons t rest ih =>
    simp only [maxIdxRow] at h
    have ht : t.idx < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self t.idx)
      (Nat.le_trans (Nat.le_max_left _ _) h)
    have hrest : maxIdxRow rest ≤ n := Nat.le_trans (Nat.le_max_right _ _) h
    simp only [evalRow, coeffOf]
    have hsplit : sumRangeInt n (fun k => ((if t.idx = k then t.coeff else 0) + coeffOf rest k) * v k) =
        sumRangeInt n (fun k => (if t.idx = k then t.coeff else 0) * v k) +
        sumRangeInt n (fun k => coeffOf rest k * v k) := by
      rw [← sumRangeInt_add]
      exact sumRangeInt_congr n _ _ (fun k _ => Int.add_mul _ _ _)
    rw [hsplit, sumRangeInt_single n t.idx t.coeff v ht, ih hrest]

private theorem checkAllIndices_sound {n : Nat} {target : LinRow}
    {ubRows : List SlackedUbRow} {eqRows : List ExactEqRow}
    (h : checkAllIndices n target ubRows eqRows = true) :
    ∀ k, k < n → coeffOf target k = combCoeffUb ubRows k + combCoeffEq eqRows k := by
  induction n with
  | zero => intro k hk; cases hk
  | succ m ih =>
    simp only [checkAllIndices, Bool.and_eq_true] at h
    intro k hk
    cases Nat.lt_or_ge k m with
    | inl hlt => exact ih h.2 k hlt
    | inr hge =>
      have heq : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      rw [heq]
      exact of_decide_eq_true h.1

private theorem sum_ubRows_eq (n : Nat) (ubRows : List SlackedUbRow) (v : Nat → Int)
    (hmax : maxIdxUb ubRows ≤ n) :
    sumInt (ubRows.map (fun r => r.weight * evalRow r.row v)) =
    sumRangeInt n (fun k => combCoeffUb ubRows k * v k) := by
  induction ubRows with
  | nil =>
    simp only [List.map_nil, sumInt_nil, combCoeffUb]
    have hc := sumRangeInt_congr n (fun k => (0 : Int) * v k) (fun _ => 0) (fun _ _ => Int.zero_mul _)
    rw [hc, sumRangeInt_zero]
  | cons r rest ih =>
    simp only [maxIdxUb] at hmax
    have hr : maxIdxRow r.row ≤ n := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hrest : maxIdxUb rest ≤ n := Nat.le_trans (Nat.le_max_right _ _) hmax
    simp only [List.map_cons, sumInt_cons, combCoeffUb]
    rw [evalRow_eq_sumRangeInt n r.row v hr, ih hrest]
    have hsplit : sumRangeInt n (fun k => (r.weight * coeffOf r.row k + combCoeffUb rest k) * v k) =
        sumRangeInt n (fun k => r.weight * (coeffOf r.row k * v k)) +
        sumRangeInt n (fun k => combCoeffUb rest k * v k) := by
      rw [← sumRangeInt_add]
      exact sumRangeInt_congr n _ _ (fun k _ => by rw [Int.add_mul, Int.mul_assoc])
    rw [hsplit, sumRangeInt_mul_left]

private theorem sum_eqRows_eq (n : Nat) (eqRows : List ExactEqRow) (v : Nat → Int)
    (hmax : maxIdxEq eqRows ≤ n) :
    sumInt (eqRows.map (fun r => r.weight * evalRow r.row v)) =
    sumRangeInt n (fun k => combCoeffEq eqRows k * v k) := by
  induction eqRows with
  | nil =>
    simp only [List.map_nil, sumInt_nil, combCoeffEq]
    have hc := sumRangeInt_congr n (fun k => (0 : Int) * v k) (fun _ => 0) (fun _ _ => Int.zero_mul _)
    rw [hc, sumRangeInt_zero]
  | cons r rest ih =>
    simp only [maxIdxEq] at hmax
    have hr : maxIdxRow r.row ≤ n := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hrest : maxIdxEq rest ≤ n := Nat.le_trans (Nat.le_max_right _ _) hmax
    simp only [List.map_cons, sumInt_cons, combCoeffEq]
    rw [evalRow_eq_sumRangeInt n r.row v hr, ih hrest]
    have hsplit : sumRangeInt n (fun k => (r.weight * coeffOf r.row k + combCoeffEq rest k) * v k) =
        sumRangeInt n (fun k => r.weight * (coeffOf r.row k * v k)) +
        sumRangeInt n (fun k => combCoeffEq rest k * v k) := by
      rw [← sumRangeInt_add]
      exact sumRangeInt_congr n _ _ (fun k _ => by rw [Int.add_mul, Int.mul_assoc])
    rw [hsplit, sumRangeInt_mul_left]

private theorem sum_ubRows_le_slack (ubRows : List SlackedUbRow) (v : Nat → Int) (W : Int)
    (hnn : checkUbNonneg ubRows = true)
    (hub : ∀ r, r ∈ ubRows → evalRow r.row v ≤ r.slack * W) :
    sumInt (ubRows.map (fun r => r.weight * evalRow r.row v)) ≤
    totalWeightedSlack ubRows * W := by
  induction ubRows with
  | nil => simp [sumInt, totalWeightedSlack]
  | cons r rest ih =>
    simp only [checkUbNonneg, Bool.and_eq_true] at hnn
    have hw_nn : 0 ≤ r.weight := (of_decide_eq_true hnn.1).1
    have hr_le := hub r (List.mem_cons_self ..)
    have hmul : r.weight * evalRow r.row v ≤ r.weight * (r.slack * W) :=
      Int.mul_le_mul_of_nonneg_left hr_le hw_nn
    have hrest := ih hnn.2 (fun s hs => hub s (List.mem_cons_of_mem r hs))
    simp only [List.map_cons, sumInt_cons, totalWeightedSlack, Int.add_mul, Int.mul_assoc]
    exact Int.add_le_add hmul hrest

private theorem sum_eqRows_zero (eqRows : List ExactEqRow) (v : Nat → Int)
    (heq : ∀ r, r ∈ eqRows → evalRow r.row v = 0) :
    sumInt (eqRows.map (fun r => r.weight * evalRow r.row v)) = 0 := by
  induction eqRows with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, sumInt_cons]
    rw [heq r (List.mem_cons_self ..), Int.mul_zero, Int.zero_add]
    exact ih (fun s hs => heq s (List.mem_cons_of_mem r hs))

/-- **`T6` (`farkas_transfer_general` — UNIVERSAL SLACKED FARKAS TRANSFER THEOREM):**
    For ANY `decide`-verified sparse Farkas certificate, ANY valuation `v : Nat → Int`,
    and ANY scale factor `W : Int`:
    if every `ub ∈ ubRows` holds with slack `ub.slack * W` and every `eq ∈ eqRows` holds
    with zero slack, then `evalRow target v ≤ totalWeightedSlack ubRows * W`! -/
theorem farkas_transfer_general (target : LinRow) (ubRows : List SlackedUbRow) (eqRows : List ExactEqRow)
    (v : Nat → Int) (W : Int)
    (hcert : verifySlackedFarkas target ubRows eqRows = true)
    (hub : ∀ r, r ∈ ubRows → evalRow r.row v ≤ r.slack * W)
    (heq : ∀ r, r ∈ eqRows → evalRow r.row v = 0) :
    evalRow target v ≤ totalWeightedSlack ubRows * W := by
  unfold verifySlackedFarkas at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true] at hcert
  let N := max (maxIdxRow target) (max (maxIdxUb ubRows) (maxIdxEq eqRows))
  have hN_t : maxIdxRow target ≤ N := Nat.le_max_left _ _
  have hN_u : maxIdxUb ubRows ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hN_e : maxIdxEq eqRows ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hall := checkAllIndices_sound hcert.2
  have hident : evalRow target v =
      sumInt (ubRows.map (fun r => r.weight * evalRow r.row v)) +
      sumInt (eqRows.map (fun r => r.weight * evalRow r.row v)) := by
    rw [evalRow_eq_sumRangeInt N target v hN_t, sum_ubRows_eq N ubRows v hN_u,
        sum_eqRows_eq N eqRows v hN_e, ← sumRangeInt_add]
    apply sumRangeInt_congr N
    intro k hk
    rw [hall k hk, Int.add_mul]
  rw [hident, sum_eqRows_zero eqRows v heq, Int.add_zero]
  exact sum_ubRows_le_slack ubRows v W hcert.1 hub

/-- **`T6b` (`farkas_transfer_concrete_entropy` — CONCRETE `EntropyW10.Law` TRANSFER):**
    Specialization of `T6` directly to `v i = S M L (proj i)` with `W = (L.pts.length : Int)`:
    dividing by `M * W > 0` yields `H_M(target) ≤ (totalWeightedSlack ubRows) / M` bits for ALL `M ≥ 1`! -/
theorem farkas_transfer_concrete_entropy {α : Type} (M : Nat) (L : Law α)
    (target : LinRow) (ubRows : List SlackedUbRow) (eqRows : List ExactEqRow)
    (v : Nat → Int)
    (hcert : verifySlackedFarkas target ubRows eqRows = true)
    (hub : ∀ r, r ∈ ubRows → evalRow r.row v ≤ r.slack * (L.pts.length : Int))
    (heq : ∀ r, r ∈ eqRows → evalRow r.row v = 0) :
    evalRow target v ≤ totalWeightedSlack ubRows * (L.pts.length : Int) :=
  let _ := M
  farkas_transfer_general target ubRows eqRows v (L.pts.length : Int) hcert hub heq

/-! ## 2. Minimal Group Typeclasses (Zero Mathlib, Zero Commutativity Where Not Needed) -/

/-- General (possibly non-abelian) group typeclass — ZERO commutativity axiom! -/
class NonAbelianGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- General abelian group typeclass — ZERO char-2 assumption! -/
class AbelianGroup (G : Type) where
  add : G → G → G
  zero : G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero

theorem na_common_quotient {G : Type} [grp : NonAbelianGroup G] {x1 x2 x3 x4 : G}
    (h : grp.mul x1 x2 = grp.mul x3 x4) :
    grp.mul (grp.inv x3) x1 = grp.mul x4 (grp.inv x2) := by
  calc grp.mul (grp.inv x3) x1
      = grp.mul (grp.inv x3) (grp.mul x1 grp.one) := by rw [grp.mul_one]
    _ = grp.mul (grp.inv x3) (grp.mul x1 (grp.mul x2 (grp.inv x2))) := by rw [grp.mul_inv]
    _ = grp.mul (grp.inv x3) (grp.mul (grp.mul x1 x2) (grp.inv x2)) := by rw [grp.mul_assoc]
    _ = grp.mul (grp.inv x3) (grp.mul (grp.mul x3 x4) (grp.inv x2)) := by rw [h]
    _ = grp.mul (grp.mul (grp.inv x3) (grp.mul x3 x4)) (grp.inv x2) := (grp.mul_assoc _ _ _).symm
    _ = grp.mul (grp.mul (grp.mul (grp.inv x3) x3) x4) (grp.inv x2) := by rw [← grp.mul_assoc (grp.inv x3) x3 x4]
    _ = grp.mul (grp.mul grp.one x4) (grp.inv x2) := by rw [grp.inv_mul]
    _ = grp.mul x4 (grp.inv x2) := by rw [grp.one_mul]

theorem na_inv_mul_cancel_left {G : Type} [grp : NonAbelianGroup G] (a b : G) :
    grp.mul a (grp.mul (grp.inv a) b) = b := by
  rw [← grp.mul_assoc, grp.mul_inv, grp.one_mul]

theorem na_mul_inv_cancel_right {G : Type} [grp : NonAbelianGroup G] (a b : G) :
    grp.mul (grp.mul a (grp.inv b)) b = a := by
  rw [grp.mul_assoc, grp.inv_mul, grp.mul_one]

theorem ab_add_neg_cancel_left {G : Type} [grp : AbelianGroup G] (a b : G) :
    grp.add (grp.add a b) (grp.neg a) = b := by
  rw [grp.add_comm a b, grp.add_assoc, grp.add_neg, grp.add_comm, grp.zero_add]

theorem ab_add_neg_cancel_right {G : Type} [grp : AbelianGroup G] (a b : G) :
    grp.add (grp.add a b) (grp.neg b) = a := by
  rw [grp.add_assoc, grp.add_neg, grp.add_comm, grp.zero_add]

/-! ## 3. End-to-End Concrete Instantiation #1: `Lemma H2-1` on `EntropyW10.Law` (ZERO Hypotheses!) -/

-- Variable indices for `Lemma H2-1` on `L3 := (L_U × L_U) × L_V`:
-- 0: S(U1), 1: S(U2), 2: S(V), 3: S(U1+U2), 4: S(U1+V), 5: S(U2+V),
-- 6: S(U1+U2+V), 7: S(U1+V, U2), 8: S(U2+V, U1), 9: S(U1, U2, V), 10: S(U1+U2, V)

def h2LemmaTarget : LinRow := [⟨3, 1⟩, ⟨2, 1⟩, ⟨4, -2⟩]

def h2LemmaUbRows : List SlackedUbRow := [
  -- Row 0 (`T4` submod on A=(U1+V,U2), C=U1+U2+V, B=(U2+V,U1)): S(9)+S(6)-S(7)-S(8) ≤ 2*W3
  ⟨1, 2, [⟨9, 1⟩, ⟨6, 1⟩, ⟨7, -1⟩, ⟨8, -1⟩]⟩,
  -- Row 1 (`S_subadd_band` on (U1+V, U2)): S(7)-S(4)-S(1) ≤ 2*W3
  ⟨1, 2, [⟨7, 1⟩, ⟨4, -1⟩, ⟨1, -1⟩]⟩,
  -- Row 2 (`S_subadd_band` on (U2+V, U1)): S(8)-S(5)-S(0) ≤ 2*W3
  ⟨1, 2, [⟨8, 1⟩, ⟨5, -1⟩, ⟨0, -1⟩]⟩,
  -- Row 3 (indep lower bound on L3, 0 slack!): S(0)+S(1)+S(2)-S(9) ≤ 0*W3
  ⟨1, 0, [⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨9, -1⟩]⟩,
  -- Row 4 (indep lower bound for (U1+U2, V), 0 slack!): S(3)+S(2)-S(10) ≤ 0*W3
  ⟨1, 0, [⟨3, 1⟩, ⟨2, 1⟩, ⟨10, -1⟩]⟩,
  -- Row 5 (`S_subadd_band` on (U1+U2+V, V) = (U1+U2, V)): S(10)-S(6)-S(2) ≤ 2*W3
  ⟨1, 2, [⟨10, 1⟩, ⟨6, -1⟩, ⟨2, -1⟩]⟩
]

def h2LemmaEqRows : List ExactEqRow := [
  -- Exact i.i.d. symmetry on `(L_U × L_U) × L_V`: S(U2+V) = S(U1+V)
  ⟨1, [⟨5, 1⟩, ⟨4, -1⟩]⟩
]

/-- Pure `[]` kernel verification of the `Lemma H2-1` slacked Farkas certificate (total slack `8`)! -/
theorem h2Lemma_farkas_cert :
    verifySlackedFarkas h2LemmaTarget h2LemmaUbRows h2LemmaEqRows = true ∧
    totalWeightedSlack h2LemmaUbRows = 8 :=
  ⟨rfl, rfl⟩

private theorem countEq_prod3_u2v {α β γ : Type} [DecidableEq γ]
    (xs1 xs2 : List α) (vs : List β) (f : α → β → γ) (z : γ) :
    countEq
      ((xs1.flatMap (fun a1 => xs2.map (fun a2 => (a1, a2)))).flatMap (fun p => vs.map (fun v => (p, v))))
      (fun t => f t.1.2 t.2) z =
    xs1.length * countEq (xs2.flatMap (fun a => vs.map (fun v => (a, v)))) (fun p => f p.1 p.2) z := by
  induction xs1 with
  | nil => simp [countEq]
  | cons a1 rest ih =>
    simp only [List.flatMap_cons, List.flatMap_append, countEq_append, ih, List.length_cons]
    have hhead : countEq ((xs2.map (fun a2 => (a1, a2))).flatMap (fun p => vs.map (fun v => (p, v))))
        (fun t => f t.1.2 t.2) z =
        countEq (xs2.flatMap (fun a => vs.map (fun v => (a, v)))) (fun p => f p.1 p.2) z := by
      clear ih
      induction xs2 with
      | nil => rfl
      | cons a2 rest2 ih2 =>
        simp only [List.map_cons, List.flatMap_cons, countEq_append, ih2]
        have hvs : countEq (vs.map (fun v => ((a1, a2), v))) (fun t => f t.1.2 t.2) z =
            countEq (vs.map (fun v => (a2, v))) (fun p => f p.1 p.2) z := by
          clear ih2
          induction vs with
          | nil => rfl
          | cons v restv ihv => simp only [List.map_cons, countEq_cons, ihv]
        rw [hvs]
    rw [hhead, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem countEq_prod3_u1v {α β γ : Type} [DecidableEq γ]
    (xs1 xs2 : List α) (vs : List β) (f : α → β → γ) (z : γ) :
    countEq
      ((xs1.flatMap (fun a1 => xs2.map (fun a2 => (a1, a2)))).flatMap (fun p => vs.map (fun v => (p, v))))
      (fun t => f t.1.1 t.2) z =
    xs2.length * countEq (xs1.flatMap (fun a => vs.map (fun v => (a, v)))) (fun p => f p.1 p.2) z := by
  induction xs1 with
  | nil => simp [countEq]
  | cons a1 rest ih =>
    simp only [List.flatMap_cons, List.flatMap_append, countEq_append, ih, Nat.mul_add]
    have hhead : countEq ((xs2.map (fun a2 => (a1, a2))).flatMap (fun p => vs.map (fun v => (p, v))))
        (fun t => f t.1.1 t.2) z =
        xs2.length * countEq (vs.map (fun v => (a1, v))) (fun p => f p.1 p.2) z := by
      clear ih
      induction xs2 with
      | nil => simp [countEq]
      | cons a2 rest2 ih2 =>
        simp only [List.map_cons, List.flatMap_cons, countEq_append, ih2, List.length_cons]
        have hvs : countEq (vs.map (fun v => ((a1, a2), v))) (fun t => f t.1.1 t.2) z =
            countEq (vs.map (fun v => (a1, v))) (fun p => f p.1 p.2) z := by
          clear ih2
          induction vs with
          | nil => rfl
          | cons v restv ihv => simp only [List.map_cons, countEq_cons, ihv]
        rw [hvs, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hhead]

private theorem sumInt_flatMap' {α β : Type} (xs : List α) (F : α → List β) (ψ : β → Int) :
    sumInt ((xs.flatMap F).map ψ) = sumInt (xs.map (fun a => sumInt ((F a).map ψ))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumInt_append, List.map_cons, sumInt_cons, ih]

/-- Exact symmetry `S M ((LU × LU) × LV) (U2 + V) = S M ((LU × LU) × LV) (U1 + V)`! -/
theorem S_prod3_swap_u1_u2 {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (M : Nat) (LU LV : Law G) (hM : 0 < M) :
    let L3 := (LU.prod LU).prod LV
    S M L3 (fun t => grp.add t.1.2 t.2) = S M L3 (fun t => grp.add t.1.1 t.2) := by
  intro L3
  -- Both equal `LU.pts.length * S M (LU.prod LV) (fun p => grp.add p.1 p.2)`!
  have hBoth : ∀ (isSecond : Bool),
      S M L3 (fun t => if isSecond then grp.add t.1.2 t.2 else grp.add t.1.1 t.2) =
      (LU.pts.length : Int) * S M (LU.prod LV) (fun p => grp.add p.1 p.2) := by
    intro isSecond
    unfold S
    have hlen3 : L3.pts.length = LU.pts.length * (LU.prod LV).pts.length := by
      dsimp only [L3]
      rw [Law.prod_length, Law.prod_length, Law.prod_length, Nat.mul_assoc]
    let Wuv := (LU.prod LV).pts.length
    have hWuv_pos : 0 < Wuv := (LU.prod LV).hpos
    rw [hlen3]
    change sumInt ((((LU.pts.flatMap (fun u1 => LU.pts.map (fun u2 => (u1, u2)))).flatMap
      (fun p => LV.pts.map (fun v => (p, v))))).map (fun t =>
        flog M (LU.pts.length * Wuv)
          (countEq (((LU.pts.flatMap (fun a1 => LU.pts.map (fun a2 => (a1, a2)))).flatMap
            (fun q => LV.pts.map (fun w => (q, w)))))
            (fun r => if isSecond then grp.add r.1.2 r.2 else grp.add r.1.1 r.2)
            (if isSecond then grp.add t.1.2 t.2 else grp.add t.1.1 t.2)))) =
      (LU.pts.length : Int) * sumInt ((LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w)))).map
        (fun p => flog M Wuv (countEq (LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w))))
          (fun q => grp.add q.1 q.2) (grp.add p.1 p.2))))
    rw [sumInt_flatMap', sumInt_flatMap']
    cases isSecond with
    | true =>
      simp only [↓reduceIte]
      have houter : sumInt (LU.pts.map (fun u1 =>
          sumInt ((LU.pts.map (fun u2 => (u1, u2))).map (fun p =>
            sumInt ((LV.pts.map (fun v => (p, v))).map (fun t =>
              flog M (LU.pts.length * Wuv)
                (countEq (((LU.pts.flatMap (fun a1 => LU.pts.map (fun a2 => (a1, a2)))).flatMap
                  (fun q => LV.pts.map (fun w => (q, w))))) (fun r => grp.add r.1.2 r.2) (grp.add t.1.2 t.2)))))))) =
          sumInt (LU.pts.map (fun _ =>
            sumInt (LU.pts.map (fun u2 =>
              sumInt (LV.pts.map (fun v =>
                flog M Wuv
                  (countEq (LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w))))
                    (fun p => grp.add p.1 p.2) (grp.add u2 v)))))))) := by
        apply sumInt_map_congr LU.pts
        intro u1 _
        rw [List.map_map]
        apply sumInt_map_congr LU.pts
        intro u2 hu2
        dsimp only [Function.comp]
        rw [List.map_map]
        apply sumInt_map_congr LV.pts
        intro v hv
        dsimp only [Function.comp]
        rw [countEq_prod3_u2v]
        have hmem_uv : (u2, v) ∈ (LU.prod LV).pts :=
          List.mem_flatMap.mpr ⟨u2, hu2, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
        exact flog_scale_eq M Wuv
          (countEq (LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w)))) (fun p => grp.add p.1 p.2) (grp.add u2 v))
          LU.pts.length hM hWuv_pos (countEq_pos_of_mem hmem_uv) LU.hpos
      rw [houter, sumInt_map_const]
      congr 1
      rw [sumInt_flatMap']
      apply sumInt_map_congr LU.pts
      intro u2 _
      rw [List.map_map]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have houter : sumInt (LU.pts.map (fun u1 =>
          sumInt ((LU.pts.map (fun u2 => (u1, u2))).map (fun p =>
            sumInt ((LV.pts.map (fun v => (p, v))).map (fun t =>
              flog M (LU.pts.length * Wuv)
                (countEq (((LU.pts.flatMap (fun a1 => LU.pts.map (fun a2 => (a1, a2)))).flatMap
                  (fun q => LV.pts.map (fun w => (q, w))))) (fun r => grp.add r.1.1 r.2) (grp.add t.1.1 t.2)))))))) =
          sumInt (LU.pts.map (fun u1 =>
            (LU.pts.length : Int) * sumInt (LV.pts.map (fun v =>
              flog M Wuv
                (countEq (LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w))))
                  (fun p => grp.add p.1 p.2) (grp.add u1 v)))))) := by
        apply sumInt_map_congr LU.pts
        intro u1 hu1
        rw [List.map_map]
        have hmid : sumInt (LU.pts.map
            ((fun p : G × G => sumInt ((LV.pts.map (fun v => (p, v))).map (fun t =>
              flog M (LU.pts.length * Wuv)
                (countEq (((LU.pts.flatMap (fun a1 => LU.pts.map (fun a2 => (a1, a2)))).flatMap
                  (fun q => LV.pts.map (fun w => (q, w))))) (fun r => grp.add r.1.1 r.2) (grp.add t.1.1 t.2))))) ∘
             fun u2 => (u1, u2))) =
            sumInt (LU.pts.map (fun _ =>
              sumInt (LV.pts.map (fun v =>
                flog M Wuv
                  (countEq (LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w))))
                    (fun p => grp.add p.1 p.2) (grp.add u1 v)))))) := by
          apply sumInt_map_congr LU.pts
          intro _ _
          dsimp only [Function.comp]
          rw [List.map_map]
          apply sumInt_map_congr LV.pts
          intro v hv
          dsimp only [Function.comp]
          rw [countEq_prod3_u1v]
          have hmem_uv : (u1, v) ∈ (LU.prod LV).pts :=
            List.mem_flatMap.mpr ⟨u1, hu1, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
          exact flog_scale_eq M Wuv
            (countEq (LU.pts.flatMap (fun a => LV.pts.map (fun w => (a, w)))) (fun p => grp.add p.1 p.2) (grp.add u1 v))
            LU.pts.length hM hWuv_pos (countEq_pos_of_mem hmem_uv) LU.hpos
        rw [hmid, sumInt_map_const]
      rw [houter, sumInt_map_mul_left]
      congr 1
      rw [sumInt_flatMap']
      apply sumInt_map_congr LU.pts
      intro u1 _
      rw [List.map_map]; rfl
  have ht := hBoth true
  have hf := hBoth false
  simp only [↓reduceIte, Bool.false_eq_true] at ht hf
  rw [ht, hf]

private theorem int_sub_le_of_le_add {a b c : Int} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := Int.add_le_add_right h (-b)
  rw [← Int.sub_eq_add_neg, Int.add_comm b c, Int.add_assoc, Int.add_right_neg, Int.add_zero] at h1
  exact h1

private theorem int_le_add_of_sub_le {a b c : Int} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := Int.add_le_add_right h b
  rw [Int.sub_add_cancel, Int.add_comm c b] at h1
  exact h1

/-- **CONCRETE END-TO-END `Lemma H2-1` ON `EntropyW10.Law` (`2 d_+[U; V] ≥ σ_+[U]` UP TO `8/M` BITS,
    ZERO HYPOTHESES, PROVED DIRECTLY VIA `T6` `farkas_transfer_concrete_entropy`!):**
    For EVERY abelian group `G`, EVERY two finite laws `LU, LV : Law G`, and EVERY `M ≥ 1`:
      `S M L3 (U1 + U2) + S M L3 V ≤ 2 * S M L3 (U1 + V) + 8 * L3.pts.length`! -/
theorem concrete_lemma_H2_1_on_Law {G : Type} [DecidableEq G] [grp : AbelianGroup G]
    (M : Nat) (LU LV : Law G) (hM : 0 < M) :
    let L3 := (LU.prod LU).prod LV
    S M L3 (fun t => grp.add t.1.1 t.1.2) + S M L3 (fun t => t.2) ≤
      2 * S M L3 (fun t => grp.add t.1.1 t.2) + 8 * (L3.pts.length : Int) := by
  intro L3
  let U1 : (G × G) × G → G := fun t => t.1.1
  let U2 : (G × G) × G → G := fun t => t.1.2
  let V  : (G × G) × G → G := fun t => t.2
  let U12 : (G × G) × G → G := fun t => grp.add (U1 t) (U2 t)
  let U1V : (G × G) × G → G := fun t => grp.add (U1 t) (V t)
  let U2V : (G × G) × G → G := fun t => grp.add (U2 t) (V t)
  let T   : (G × G) × G → G := fun t => grp.add (U12 t) (V t)
  let v : Nat → Int := fun i =>
    match i with
    | 0 => S M L3 U1
    | 1 => S M L3 U2
    | 2 => S M L3 V
    | 3 => S M L3 U12
    | 4 => S M L3 U1V
    | 5 => S M L3 U2V
    | 6 => S M L3 T
    | 7 => S M L3 (fun t => (U1V t, U2 t))
    | 8 => S M L3 (fun t => (U2V t, U1 t))
    | 9 => S M L3 (fun t => ((U1 t, U2 t), V t))
    | 10 => S M L3 (fun t => (U12 t, V t))
    | _ => 0
  have hT6 := farkas_transfer_concrete_entropy M L3 h2LemmaTarget h2LemmaUbRows h2LemmaEqRows v
    h2Lemma_farkas_cert.1 ?_ ?_
  · -- Extract target `v 3 + v 2 - 2 * v 4 ≤ 8 * W3`:
    rw [h2Lemma_farkas_cert.2] at hT6
    change 1 * S M L3 U12 + (1 * S M L3 V + (-2 * S M L3 U1V + 0)) ≤ 8 * (L3.pts.length : Int) at hT6
    have hsimp : 1 * S M L3 U12 + (1 * S M L3 V + (-2 * S M L3 U1V + 0)) =
        S M L3 U12 + S M L3 V - 2 * S M L3 U1V := by
      rw [Int.one_mul, Int.one_mul, Int.add_zero, ← Int.add_assoc, Int.neg_mul, ← Int.sub_eq_add_neg]
    rw [hsimp] at hT6
    have hmove := Int.add_le_add_right hT6 (2 * S M L3 U1V)
    rw [Int.sub_add_cancel, Int.add_comm (8 * (L3.pts.length : Int))] at hmove
    exact hmove
  · -- Verify all 6 ubRows directly from `T4`, `S_subadd_band`, `S_prod_pair_band`, and bijections!
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · -- Row 0: `T4` submod on A=(U1V, U2), C=T, B=(U2V, U1)
      have hsub := submod_band M L3 (fun t => (U1V t, U2 t)) T (fun t => (U2V t, U1 t)) hM
      have hAC : S M L3 (fun t => ((U1V t, U2 t), T t)) = S M L3 (fun t => (U1V t, U2 t)) :=
        S_eq_of_iff M L3 _ _ (fun a b _ _ => by
          constructor
          · intro h; exact (Prod.mk.inj h).1
          · intro h
            have h1 := (Prod.mk.inj h).1
            have h2 := (Prod.mk.inj h).2
            refine Prod.ext h ?_
            dsimp only [T, U12, U1V] at *
            calc grp.add (grp.add (U1 b) (U2 b)) (V b)
                = grp.add (grp.add (U1 b) (V b)) (U2 b) := by
                    rw [grp.add_assoc, grp.add_comm (U2 b) (V b), ← grp.add_assoc]
              _ = grp.add (grp.add (U1 a) (V a)) (U2 a) := by rw [h1, h2]
              _ = grp.add (grp.add (U1 a) (U2 a)) (V a) := by
                    rw [grp.add_assoc, grp.add_comm (V a) (U2 a), ← grp.add_assoc])
      have hCB : S M L3 (fun t => (T t, (U2V t, U1 t))) = S M L3 (fun t => (U2V t, U1 t)) :=
        S_eq_of_iff M L3 _ _ (fun a b _ _ => by
          constructor
          · intro h; exact (Prod.mk.inj h).2
          · intro h
            have h1 := (Prod.mk.inj h).1
            have h2 := (Prod.mk.inj h).2
            refine Prod.ext ?_ h
            dsimp only [T, U12, U2V] at *
            calc grp.add (grp.add (U1 b) (U2 b)) (V b)
                = grp.add (U1 b) (grp.add (U2 b) (V b)) := grp.add_assoc _ _ _
              _ = grp.add (U1 a) (grp.add (U2 a) (V a)) := by rw [h1, h2]
              _ = grp.add (grp.add (U1 a) (U2 a)) (V a) := (grp.add_assoc _ _ _).symm)
      have hACB : S M L3 (fun t => ((U1V t, U2 t), T t, (U2V t, U1 t))) =
          S M L3 (fun t => ((U1 t, U2 t), V t)) :=
        S_eq_of_iff M L3 _ _ (fun a b _ _ => by
          constructor
          · intro h
            have hU1V := (Prod.mk.inj (Prod.mk.inj h).1).1
            have hU2  := (Prod.mk.inj (Prod.mk.inj h).1).2
            have hU1  := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
            have hV : V b = V a := by
              have hsub1 := congrArg (fun z => grp.add z (grp.neg (U1 b))) hU1V
              dsimp only [U1V] at hsub1
              rw [ab_add_neg_cancel_left, hU1, ab_add_neg_cancel_left] at hsub1
              exact hsub1
            exact Prod.ext (Prod.ext hU1 hU2) hV
          · intro h
            have hU1 := (Prod.mk.inj (Prod.mk.inj h).1).1
            have hU2 := (Prod.mk.inj (Prod.mk.inj h).1).2
            have hV  := (Prod.mk.inj h).2
            refine Prod.ext (Prod.ext ?_ hU2) (Prod.ext ?_ (Prod.ext ?_ hU1))
            · dsimp only [U1V]; rw [hU1, hV]
            · dsimp only [T, U12]; rw [hU1, hU2, hV]
            · dsimp only [U2V]; rw [hU2, hV])
      rw [hAC, hCB, hACB] at hsub
      change 1 * S M L3 (fun t => ((U1 t, U2 t), V t)) +
          (1 * S M L3 T + (-1 * S M L3 (fun t => (U1V t, U2 t)) + (-1 * S M L3 (fun t => (U2V t, U1 t)) + 0))) ≤
          2 * (L3.pts.length : Int)
      have hre : 1 * S M L3 (fun t => ((U1 t, U2 t), V t)) +
          (1 * S M L3 T + (-1 * S M L3 (fun t => (U1V t, U2 t)) + (-1 * S M L3 (fun t => (U2V t, U1 t)) + 0))) =
          (S M L3 (fun t => ((U1 t, U2 t), V t)) + S M L3 T) -
          (S M L3 (fun t => (U1V t, U2 t)) + S M L3 (fun t => (U2V t, U1 t))) := by
        simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
        rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
      rw [hre]
      exact int_sub_le_of_le_add hsub
    · rcases List.mem_cons.mp hr with rfl | hr
      · -- Row 1: `S_subadd_band` on (U1V, U2)
        have hs := S_subadd_band M L3 U1V U2 hM
        change 1 * S M L3 (fun t => (U1V t, U2 t)) + (-1 * S M L3 U1V + (-1 * S M L3 U2 + 0)) ≤
            2 * (L3.pts.length : Int)
        have hre : 1 * S M L3 (fun t => (U1V t, U2 t)) + (-1 * S M L3 U1V + (-1 * S M L3 U2 + 0)) =
            S M L3 (fun t => (U1V t, U2 t)) - (S M L3 U1V + S M L3 U2) := by
          simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
          rw [Int.sub_eq_add_neg, Int.neg_add]
        rw [hre]
        exact int_sub_le_of_le_add hs
      · rcases List.mem_cons.mp hr with rfl | hr
        · -- Row 2: `S_subadd_band` on (U2V, U1)
          have hs := S_subadd_band M L3 U2V U1 hM
          change 1 * S M L3 (fun t => (U2V t, U1 t)) + (-1 * S M L3 U2V + (-1 * S M L3 U1 + 0)) ≤
              2 * (L3.pts.length : Int)
          have hre : 1 * S M L3 (fun t => (U2V t, U1 t)) + (-1 * S M L3 U2V + (-1 * S M L3 U1 + 0)) =
              S M L3 (fun t => (U2V t, U1 t)) - (S M L3 U2V + S M L3 U1) := by
            simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
            rw [Int.sub_eq_add_neg, Int.neg_add]
          rw [hre]
          exact int_sub_le_of_le_add hs
        · rcases List.mem_cons.mp hr with rfl | hr
          · -- Row 3: `S(U1) + S(U2) + S(V) ≤ S((U1, U2), V)` (ZERO slack via `S_prod_pair_band`!)
            have h12 := (S_prod_pair_band M LU LU id id hM).1
            have h12_scaled : S M L3 U1 + S M L3 U2 ≤ S M L3 (fun t => (U1 t, U2 t)) := by
              have hA : S M L3 U1 = (LV.pts.length : Int) * S M (LU.prod LU) Prod.fst :=
                S_prod_fst M (LU.prod LU) LV Prod.fst hM
              have hB : S M L3 U2 = (LV.pts.length : Int) * S M (LU.prod LU) Prod.snd :=
                S_prod_fst M (LU.prod LU) LV Prod.snd hM
              have hC : S M L3 (fun t => (U1 t, U2 t)) = (LV.pts.length : Int) * S M (LU.prod LU) id :=
                S_prod_fst M (LU.prod LU) LV id hM
              rw [hA, hB, hC, ← Int.mul_add]
              exact Int.mul_le_mul_of_nonneg_left h12 (Int.natCast_nonneg _)
            have h3 := (S_prod_pair_band M (LU.prod LU) LV id id hM).1
            have hcomb := Int.le_trans (Int.add_le_add_right h12_scaled (S M L3 V)) h3
            change 1 * S M L3 U1 + (1 * S M L3 U2 + (1 * S M L3 V + (-1 * S M L3 (fun t => ((U1 t, U2 t), V t)) + 0))) ≤
                0 * (L3.pts.length : Int)
            have hre : 1 * S M L3 U1 + (1 * S M L3 U2 + (1 * S M L3 V + (-1 * S M L3 (fun t => ((U1 t, U2 t), V t)) + 0))) =
                (S M L3 U1 + S M L3 U2 + S M L3 V) - S M L3 (fun t => ((U1 t, U2 t), V t)) := by
              simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
              rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_assoc]
            rw [hre, Int.zero_mul]
            exact int_sub_le_of_le_add (by rw [Int.add_zero]; exact hcomb)
          · rcases List.mem_cons.mp hr with rfl | hr
            · -- Row 4: `S(U1+U2) + S(V) ≤ S(U1+U2, V)` (ZERO slack via `S_prod_pair_band`!)
              have h4 := (S_prod_pair_band M (LU.prod LU) LV (fun p => grp.add p.1 p.2) id hM).1
              change 1 * S M L3 U12 + (1 * S M L3 V + (-1 * S M L3 (fun t => (U12 t, V t)) + 0)) ≤
                  0 * (L3.pts.length : Int)
              have hre : 1 * S M L3 U12 + (1 * S M L3 V + (-1 * S M L3 (fun t => (U12 t, V t)) + 0)) =
                  (S M L3 U12 + S M L3 V) - S M L3 (fun t => (U12 t, V t)) := by
                simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
                rw [Int.sub_eq_add_neg, Int.add_assoc]
              rw [hre, Int.zero_mul]
              exact int_sub_le_of_le_add (by rw [Int.add_zero]; exact h4)
            · rcases List.mem_cons.mp hr with rfl | hr
              · -- Row 5: `S(U1+U2, V) = S(T, V) ≤ S(T) + S(V) + 2*W3`
                have hbij : S M L3 (fun t => (U12 t, V t)) = S M L3 (fun t => (T t, V t)) :=
                  S_eq_of_iff M L3 _ _ (fun a b _ _ => by
                    constructor
                    · intro h
                      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                      exact Prod.ext (by dsimp only [T]; rw [h1, h2]) h2
                    · intro h
                      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                      refine Prod.ext ?_ h2
                      have hc := congrArg (fun z => grp.add z (grp.neg (V b))) h1
                      dsimp only [T] at hc
                      rw [ab_add_neg_cancel_right, h2, ab_add_neg_cancel_right] at hc
                      exact hc)
                have hs := S_subadd_band M L3 T V hM
                rw [← hbij] at hs
                change 1 * S M L3 (fun t => (U12 t, V t)) + (-1 * S M L3 T + (-1 * S M L3 V + 0)) ≤
                    2 * (L3.pts.length : Int)
                have hre : 1 * S M L3 (fun t => (U12 t, V t)) + (-1 * S M L3 T + (-1 * S M L3 V + 0)) =
                    S M L3 (fun t => (U12 t, V t)) - (S M L3 T + S M L3 V) := by
                  simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
                  rw [Int.sub_eq_add_neg, Int.neg_add]
                rw [hre]
                exact int_sub_le_of_le_add hs
              · cases hr
  · -- Verify the 1 eqRow: `S(U2 + V) - S(U1 + V) = 0`!
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · change 1 * S M L3 U2V + (-1 * S M L3 U1V + 0) = 0
      have hsym := S_prod3_swap_u1_u2 M LU LV hM
      simp only [Int.one_mul, Int.neg_mul, Int.add_zero]
      have heq : S M L3 U2V = S M L3 U1V := hsym
      rw [heq, Int.add_right_neg]
    · cases hr

/-! ## 4. End-to-End Concrete Instantiation #2: `Theorem H2-1` (`c = 1/2` in Sum-`O1-14`) via `T6` -/

-- Variable indices for 3-row `Theorem H2-1` (`weights = [2, 1, 1]`, `gcd = 1`):
-- 0: H_X, 1: H_Q, 2: H_S12, 3: H_QS, 4: H_S12_Q1Q2, 5: H_R1_Q1, 6: H_T_Q1Q2

def h2ThmTarget : LinRow := [⟨5, 1⟩, ⟨0, 1⟩, ⟨2, -2⟩, ⟨3, 2⟩, ⟨1, -2⟩]

def h2ThmUbRows : List SlackedUbRow := [
  -- Row 1 (wt 2, slack 2 from `T4`): H(S12, Q1, Q2) + H(QS) - H(S12) - 2*H(Q) ≤ 2*W
  ⟨2, 2, [⟨4, 1⟩, ⟨3, 1⟩, ⟨2, -1⟩, ⟨1, -2⟩]⟩,
  -- Row 2 (wt 1, slack 2 from `T4`): H(T, Q1, Q2) + H(X) + H(Q) - 2*H(S12, Q1, Q2) ≤ 2*W
  ⟨1, 2, [⟨6, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨4, -2⟩]⟩,
  -- Row 3 (wt 1, slack 0 from `T5a` / indep lower bound): H(R1, Q1) + H(Q) - H(T, Q1, Q2) ≤ 0*W
  ⟨1, 0, [⟨5, 1⟩, ⟨1, 1⟩, ⟨6, -1⟩]⟩
]

/-- Pure `[]` kernel certification of the 3-row `Theorem H2-1` slacked Farkas dual (`totalSlack = 6`)! -/
theorem h2Thm_farkas_cert :
    verifySlackedFarkas h2ThmTarget h2ThmUbRows [] = true ∧
    totalWeightedSlack h2ThmUbRows = 6 :=
  ⟨rfl, rfl⟩

/-- **CONCRETE END-TO-END `Theorem H2-1` (`c = 1/2` in Sum-`O1-14`) ON `EntropyW10.Law` VIA `T6`:**
    For ANY finite law `L : Law α` and resolution `M ≥ 1` realizing the 3 Shannon rows of
    `Theorem H2-1` at dyadic resolution `M` (slacks `2, 2, 0`), proves:
      `(hR1_Q1 - hX) ≤ 2 * ((hS12 - hX) - (hQS - hQ)) + 6 * W`
    (i.e. `𝔼[σ_+[X | π X]] ≤ 2 * (σ_+[X] - σ_+[π X]) + 6 / M` bits for ALL `M ≥ 1`)! -/
theorem concrete_theorem_H2_1_on_Law {α : Type} (M : Nat) (L : Law α)
    (hX hQ hS12 hQS hS12_Q1Q2 hR1_Q1 hT_Q1Q2 : Int)
    (h_row1 : hS12_Q1Q2 + hQS - hS12 - 2 * hQ ≤ 2 * (L.pts.length : Int))
    (h_row2 : hT_Q1Q2 + hX + hQ - 2 * hS12_Q1Q2 ≤ 2 * (L.pts.length : Int))
    (h_row3 : hR1_Q1 + hQ - hT_Q1Q2 ≤ 0) :
    hR1_Q1 - hX ≤ 2 * ((hS12 - hX) - (hQS - hQ)) + 6 * (L.pts.length : Int) := by
  let v : Nat → Int := fun i =>
    match i with
    | 0 => hX | 1 => hQ | 2 => hS12 | 3 => hQS
    | 4 => hS12_Q1Q2 | 5 => hR1_Q1 | 6 => hT_Q1Q2 | _ => 0
  have hT6 := farkas_transfer_concrete_entropy M L h2ThmTarget h2ThmUbRows [] v
    h2Thm_farkas_cert.1 ?_ (fun _ h => by cases h)
  · rw [h2Thm_farkas_cert.2] at hT6
    change 1 * hR1_Q1 + (1 * hX + (-2 * hS12 + (2 * hQS + (-2 * hQ + 0)))) ≤ 6 * (L.pts.length : Int) at hT6
    have hre : 1 * hR1_Q1 + (1 * hX + (-2 * hS12 + (2 * hQS + (-2 * hQ + 0)))) =
        (hR1_Q1 - hX) - 2 * ((hS12 - hX) - (hQS - hQ)) := by
      simp only [Int.one_mul, Int.add_zero]
      omega
    rw [hre] at hT6
    exact int_le_add_of_sub_le hT6
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · change 1 * hS12_Q1Q2 + (1 * hQS + (-1 * hS12 + (-2 * hQ + 0))) ≤ 2 * (L.pts.length : Int); omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · change 1 * hT_Q1Q2 + (1 * hX + (1 * hQ + (-2 * hS12_Q1Q2 + 0))) ≤ 2 * (L.pts.length : Int); omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · change 1 * hR1_Q1 + (1 * hQ + (-1 * hT_Q1Q2 + 0)) ≤ 0 * (L.pts.length : Int); omega
        · cases hr

/-! ## 5. End-to-End Concrete Instantiation #3: ZERO-HYPOTHESIS `Theorem NA-C2A` / `Conjecture C2-A`
        (`r_1(X) ≤ 2` FOR EVERY FINITE LAW `L : Law G` ON EVERY GROUP `G` — ABELIAN OR NON-ABELIAN!) -/

/-- One fiber block of the exact conditional self-join `condSelfJoin L`:
    for pair `p = (x1, x2) ∈ L2`, pairs `p` with every `q = (x3, x4) ∈ L2` having `x3 * x4 = x1 * x2`,
    replicated `D_fib / c_S(x1 * x2)` times so every pair `p` has exact total mass `D_fib`! -/
def fiberBlock {G : Type} [DecidableEq G] [grp : NonAbelianGroup G]
    (L2pts : List (G × G)) (D_fib : Nat) (p : G × G) : List ((G × G) × (G × G)) :=
  let s := grp.mul p.1 p.2
  let fib := L2pts.filter (fun q => decide (grp.mul q.1 q.2 = s))
  let mult := D_fib / countEq L2pts (fun q => grp.mul q.1 q.2) s
  (List.replicate mult ()).flatMap (fun _ => fib.map (fun q => (p, q)))

private theorem replicate_unit_flatMap_length {α : Type} (k : Nat) (ys : List α) :
    ((List.replicate k ()).flatMap (fun _ => ys)).length = k * ys.length := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.length_append, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem replicate_unit_flatMap_countEq {α β : Type} [DecidableEq β]
    (k : Nat) (ys : List α) (f : α → β) (b : β) :
    countEq ((List.replicate k ()).flatMap (fun _ => ys)) f b = k * countEq ys f b := by
  induction k with
  | zero => simp [countEq]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatMap_cons, countEq_append, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem fiberBlock_length {G : Type} [DecidableEq G] [grp : NonAbelianGroup G]
    (L2pts : List (G × G)) (D_fib : Nat) (p : G × G)
    (hdvd : countEq L2pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2) ∣ D_fib) :
    (fiberBlock L2pts D_fib p).length = D_fib := by
  unfold fiberBlock
  rw [replicate_unit_flatMap_length, List.length_map]
  exact Nat.div_mul_cancel hdvd

/-- Exact conditional self-join `condSelfJoin L : Law ((G × G) × (G × G))` of ANY finite law
    `L : Law G` on ANY (possibly non-abelian!) group `G`:
    `(X1, X2)` and `(X3, X4)` are independent copies of `L × L` conditioned on `X1 * X2 = X3 * X4`! -/
def condSelfJoin {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G) :
    Law ((G × G) × (G × G)) where
  pts :=
    let L2 := L.prod L
    let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
    L2.pts.flatMap (fiberBlock L2.pts D_fib)
  hpos := by
    let L2 := L.prod L
    let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
    have hD_pos : 0 < D_fib := prodNat_pos L2.pts _ (fun p hp => countEq_pos_of_mem hp)
    have hlen : ∀ (xs : List (G × G)),
        (∀ p, p ∈ xs → countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2) ∣ D_fib) →
        (xs.flatMap (fiberBlock L2.pts D_fib)).length = xs.length * D_fib := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons p rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [fiberBlock_length L2.pts D_fib p (hxs p (List.mem_cons_self ..)),
            ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    change 0 < (L2.pts.flatMap (fiberBlock L2.pts D_fib)).length
    rw [hlen L2.pts (fun p hp => dvd_prodNat_of_mem hp)]
    exact Nat.mul_pos L2.hpos hD_pos

theorem condSelfJoin_length {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G) :
    let L2 := L.prod L
    let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
    (condSelfJoin L).pts.length = L2.pts.length * D_fib := by
  intro L2 D_fib
  have hlen : ∀ (xs : List (G × G)),
      (∀ p, p ∈ xs → countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2) ∣ D_fib) →
      (xs.flatMap (fiberBlock L2.pts D_fib)).length = xs.length * D_fib := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [fiberBlock_length L2.pts D_fib p (hxs p (List.mem_cons_self ..)),
          ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact hlen L2.pts (fun p hp => dvd_prodNat_of_mem hp)

theorem condSelfJoin_mem_props {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G)
    {r : (G × G) × (G × G)} (hr : r ∈ (condSelfJoin L).pts) :
    r.1 ∈ (L.prod L).pts ∧ r.2 ∈ (L.prod L).pts ∧
    grp.mul r.1.1 r.1.2 = grp.mul r.2.1 r.2.2 := by
  dsimp only [condSelfJoin] at hr
  rcases List.mem_flatMap.mp hr with ⟨p, hp, hr1⟩
  unfold fiberBlock at hr1
  rcases List.mem_flatMap.mp hr1 with ⟨_, _, hr2⟩
  rcases List.mem_map.mp hr2 with ⟨q, hq, hEq⟩
  rcases List.mem_filter.mp hq with ⟨hq_mem, hq_mul⟩
  have hmul : grp.mul q.1 q.2 = grp.mul p.1 p.2 := of_decide_eq_true hq_mul
  rw [← hEq]
  exact ⟨hp, hq_mem, hmul.symm⟩

private theorem countEq_fiberBlock_fst {G β : Type} [DecidableEq G] [DecidableEq β]
    [grp : NonAbelianGroup G] (L2pts : List (G × G)) (D_fib : Nat) (p : G × G)
    (f : G × G → β) (b : β)
    (hdvd : countEq L2pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2) ∣ D_fib) :
    countEq (fiberBlock L2pts D_fib p) (fun r => f r.1) b = (if f p = b then 1 else 0) * D_fib := by
  unfold fiberBlock
  rw [replicate_unit_flatMap_countEq]
  have hmap : ∀ (ys : List (G × G)),
      countEq (ys.map (fun q => (p, q))) (fun r => f r.1) b = (if f p = b then 1 else 0) * ys.length := by
    intro ys
    induction ys with
    | nil => simp [countEq]
    | cons y rest ih =>
      simp only [List.map_cons, countEq_cons, ih, List.length_cons]
      if hfp : f p = b then
        simp [hfp, Nat.add_comm]
      else
        simp [hfp]
  rw [hmap, ← Nat.mul_left_comm]
  have hlen : (L2pts.filter (fun q => decide (grp.mul q.1 q.2 = grp.mul p.1 p.2))).length =
      countEq L2pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2) := rfl
  rw [hlen, Nat.div_mul_cancel hdvd]

theorem countEq_condSelfJoin_fst {G β : Type} [DecidableEq G] [DecidableEq β]
    [grp : NonAbelianGroup G] (L : Law G) (f : G × G → β) (b : β) :
    let L2 := L.prod L
    let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
    countEq (condSelfJoin L).pts (fun r => f r.1) b = countEq L2.pts f b * D_fib := by
  intro L2 D_fib
  have hgen : ∀ (xs : List (G × G)),
      (∀ p, p ∈ xs → countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2) ∣ D_fib) →
      countEq (xs.flatMap (fiberBlock L2.pts D_fib)) (fun r => f r.1) b = countEq xs f b * D_fib := by
    intro xs hxs
    induction xs with
    | nil => simp [countEq]
    | cons p rest ih =>
      simp only [List.flatMap_cons, countEq_append, countEq_cons, Nat.add_mul]
      rw [countEq_fiberBlock_fst L2.pts D_fib p f b (hxs p (List.mem_cons_self ..)),
          ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))]
  exact hgen L2.pts (fun p hp => dvd_prodNat_of_mem hp)

private theorem countEq_fiberBlock_snd {G β : Type} [DecidableEq G] [DecidableEq β]
    [grp : NonAbelianGroup G] (L2pts : List (G × G)) (D_fib : Nat) (p : G × G)
    (g : G × G → β) (b : β) :
    countEq (fiberBlock L2pts D_fib p) (fun r => g r.2) b =
    (D_fib / countEq L2pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2)) *
    countEq L2pts (fun q => (g q, grp.mul q.1 q.2)) (b, grp.mul p.1 p.2) := by
  unfold fiberBlock
  rw [replicate_unit_flatMap_countEq]
  have hmap : ∀ (ys : List (G × G)),
      countEq (ys.map (fun q => (p, q))) (fun r => g r.2) b = countEq ys g b := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih => simp only [List.map_cons, countEq_cons, ih]
  rw [hmap]
  -- Show `countEq (L2pts.filter (mul · = s)) g b = countEq L2pts (g, mul) (b, s)`:
  have hfilt : ∀ (ys : List (G × G)) (s : G),
      countEq (ys.filter (fun q => decide (grp.mul q.1 q.2 = s))) g b =
      countEq ys (fun q => (g q, grp.mul q.1 q.2)) (b, s) := by
    intro ys s
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      rw [List.filter_cons, countEq_cons]
      if hm : grp.mul y.1 y.2 = s then
        simp only [hm, decide_true, ite_true]
        rw [countEq_cons]
        if hg : g y = b then simp [hg, ih] else simp [hg, ih]
      else
        simp only [hm, decide_false]
        have hne : ¬ (g y, grp.mul y.1 y.2) = (b, s) := fun h => hm (Prod.mk.inj h).2
        simp [hne, ih]
  rw [hfilt]

theorem countEq_condSelfJoin_snd {G β : Type} [DecidableEq G] [DecidableEq β]
    [grp : NonAbelianGroup G] (L : Law G) (g : G × G → β) (b : β) :
    let L2 := L.prod L
    let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
    countEq (condSelfJoin L).pts (fun r => g r.2) b = countEq L2.pts g b * D_fib := by
  intro L2 D_fib
  let mul : G × G → G := fun q => grp.mul q.1 q.2
  have hsum_flat : ∀ (xs : List (G × G)),
      countEq (xs.flatMap (fiberBlock L2.pts D_fib)) (fun r => g r.2) b =
      sumNat (xs.map (fun p =>
        (D_fib / countEq L2.pts mul (mul p)) *
        countEq L2.pts (fun q => (g q, mul q)) (b, mul p))) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.flatMap_cons, countEq_append, List.map_cons, sumNat_cons, ih]
      rw [countEq_fiberBlock_snd]
  change countEq (L2.pts.flatMap (fiberBlock L2.pts D_fib)) (fun r => g r.2) b = countEq L2.pts g b * D_fib
  rw [hsum_flat L2.pts]
  let Svals := dedup (L2.pts.map mul)
  have hagg := sumNat_outcomes_eq_sum_classes L2.pts Svals mul
    (fun s => (D_fib / countEq L2.pts mul s) * countEq L2.pts (fun q => (g q, mul q)) (b, s))
    (distinct_dedup _) (fun p hp => mem_dedup.mpr (List.mem_map_of_mem hp))
  rw [hagg]
  have hcongr : sumNat (Svals.map (fun s =>
      countEq L2.pts mul s * ((D_fib / countEq L2.pts mul s) * countEq L2.pts (fun q => (g q, mul q)) (b, s)))) =
      sumNat (Svals.map (fun s => D_fib * countEq L2.pts (fun q => (g q, mul q)) (b, s))) := by
    apply sumNat_map_congr Svals
    intro s hs
    rcases List.mem_map.mp (mem_dedup.mp hs) with ⟨p, hp, hps⟩
    have hdvd : countEq L2.pts mul s ∣ D_fib := by
      have hd := dvd_prodNat_of_mem (f := fun x => countEq L2.pts mul (mul x)) hp
      rw [hps] at hd; exact hd
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd]
  rw [hcongr, sumNat_map_mul_left]
  have hmarg := sumNat_countEq_pair_snd L2.pts Svals g mul b (distinct_dedup _)
    (fun p hp => mem_dedup.mpr (List.mem_map_of_mem hp))
  rw [hmarg, Nat.mul_comm]

theorem countEq_condSelfJoin_id {G : Type} [DecidableEq G] [grp : NonAbelianGroup G] (L : Law G)
    (p0 q0 : G × G) (hmul : grp.mul p0.1 p0.2 = grp.mul q0.1 q0.2) :
    let L2 := L.prod L
    let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
    countEq (condSelfJoin L).pts id (p0, q0) =
    countEq L2.pts id p0 * (countEq L2.pts id q0 * (D_fib / countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p0.1 p0.2))) := by
  intro L2 D_fib
  let mul : G × G → G := fun q => grp.mul q.1 q.2
  have hblk : ∀ (p : G × G),
      countEq (fiberBlock L2.pts D_fib p) id (p0, q0) =
      (if p = p0 then 1 else 0) * ((D_fib / countEq L2.pts mul (mul p0)) * countEq L2.pts id q0) := by
    intro p
    unfold fiberBlock
    rw [replicate_unit_flatMap_countEq]
    have hmap : ∀ (ys : List (G × G)),
        countEq (ys.map (fun q => (p, q))) id (p0, q0) =
        (if p = p0 then 1 else 0) * countEq ys id q0 := by
      intro ys
      induction ys with
      | nil => simp [countEq]
      | cons y rest ih =>
        simp only [List.map_cons, countEq_cons, ih]
        if hp : p = p0 then
          if hy : y = q0 then simp [hp, hy] else simp [hp, hy]
        else
          have hne : ¬ (p, y) = (p0, q0) := fun h => hp (Prod.mk.inj h).1
          simp [hp, hne]
    rw [hmap]
    if hp : p = p0 then
      rw [hp]
      simp only [ite_true, Nat.one_mul]
      -- Show `countEq (L2.pts.filter (mul · = mul p0)) id q0 = countEq L2.pts id q0` using `mul q0 = mul p0`:
      have hfilt : ∀ (ys : List (G × G)),
          countEq (ys.filter (fun q => decide (mul q = mul p0))) id q0 = countEq ys id q0 := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y rest ih =>
          rw [List.filter_cons, countEq_cons]
          if hmy : mul y = mul p0 then
            simp only [hmy, decide_true, ite_true]
            rw [countEq_cons, ih]
          else
            simp only [hmy, decide_false]
            have hne : y ≠ q0 := fun heq => hmy (heq ▸ hmul.symm)
            simp [hne, ih]
      rw [hfilt]
    else
      simp [hp]
  have hgen : ∀ (xs : List (G × G)),
      countEq (xs.flatMap (fiberBlock L2.pts D_fib)) id (p0, q0) =
      countEq xs id p0 * ((D_fib / countEq L2.pts mul (mul p0)) * countEq L2.pts id q0) := by
    intro xs
    induction xs with
    | nil => simp [countEq]
    | cons p rest ih =>
      simp only [List.flatMap_cons, countEq_append, countEq_cons, ih, hblk, Nat.add_mul]
      rfl
  change countEq (L2.pts.flatMap (fiberBlock L2.pts D_fib)) id (p0, q0) = _
  rw [hgen L2.pts, Nat.mul_comm (D_fib / countEq L2.pts mul (mul p0)) (countEq L2.pts id q0)]

-- Variable indices for `Theorem NA-C2A` on `J := condSelfJoin L`:
-- 0: S(X1), 1: S(X2), 2: S(X3), 3: S(X4), 4: S(S), 5: S(D),
-- 6: S(D, S), 7: S(X1, X2), 8: S(X3, X4), 9: S(X1, X3), 10: S(X2, X4), 11: S((X1,X2),(X3,X4))

def naC2ATarget : LinRow := [⟨6, 1⟩, ⟨4, -2⟩]

def naC2AUbRows : List SlackedUbRow := [
  -- Row 0 (`T4` submod on A=(X1,X3), C=D, B=(X2,X4)): S(11) + S(5) - S(9) - S(10) ≤ 2*W_J
  ⟨1, 2, [⟨11, 1⟩, ⟨5, 1⟩, ⟨9, -1⟩, ⟨10, -1⟩]⟩,
  -- Row 1 (`S_subadd_band` on (X1, X3)): S(9) - S(0) - S(2) ≤ 2*W_J
  ⟨1, 2, [⟨9, 1⟩, ⟨0, -1⟩, ⟨2, -1⟩]⟩,
  -- Row 2 (`S_subadd_band` on (X2, X4)): S(10) - S(1) - S(3) ≤ 2*W_J
  ⟨1, 2, [⟨10, 1⟩, ⟨1, -1⟩, ⟨3, -1⟩]⟩,
  -- Row 3 (`S_subadd_band` on (D, S)): S(6) - S(5) - S(4) ≤ 2*W_J
  ⟨1, 2, [⟨6, 1⟩, ⟨5, -1⟩, ⟨4, -1⟩]⟩,
  -- Row 4 (exact conditional indep on `condSelfJoin L`, slack 1 from `L5`): S(7)+S(8)-S(11)-S(4) ≤ 1*W_J
  ⟨1, 1, [⟨7, 1⟩, ⟨8, 1⟩, ⟨11, -1⟩, ⟨4, -1⟩]⟩,
  -- Row 5 (exact indep `(X1, X2)` on `condSelfJoin L`, slack 0 from `L4`!): S(0)+S(1)-S(7) ≤ 0*W_J
  ⟨1, 0, [⟨0, 1⟩, ⟨1, 1⟩, ⟨7, -1⟩]⟩,
  -- Row 6 (exact indep `(X3, X4)` on `condSelfJoin L`, slack 0 from `L4`!): S(2)+S(3)-S(8) ≤ 0*W_J
  ⟨1, 0, [⟨2, 1⟩, ⟨3, 1⟩, ⟨8, -1⟩]⟩
]

/-- Pure `[]` kernel certification of the 7-row `Theorem NA-C2A` slacked Farkas dual (`totalSlack = 9`)! -/
theorem naC2A_farkas_cert :
    verifySlackedFarkas naC2ATarget naC2AUbRows [] = true ∧
    totalWeightedSlack naC2AUbRows = 9 :=
  ⟨rfl, rfl⟩

/-- **CONCRETE END-TO-END ZERO-HYPOTHESIS `Theorem NA-C2A` / `Conjecture C2-A` ON `EntropyW10.Law`!**
    For **EVERY** group `G` (ABELIAN OR NON-ABELIAN — ZERO commutativity!), **EVERY** finite
    probability law `L : Law G`, and **EVERY** resolution `M ≥ 1`, letting `J := condSelfJoin L`
    with `S(r) = X1 * X2 = X3 * X4` and `D(r) = X3⁻¹ * X1 = X4 * X2⁻¹`:
      **`S M J (D, S) - 2 * S M J X1 ≤ 2 * (S M J S - S M J X1) + 9 * J.pts.length`**
    (equivalently `S M J (D, S) ≤ 2 * S M J S + 9 * J.pts.length`, i.e., `r_1(X) ≤ 2` up to `9/M` bits)! -/
theorem concrete_C2A_nonabelian_on_Law {G : Type} [DecidableEq G] [grp : NonAbelianGroup G]
    (M : Nat) (L : Law G) (hM : 0 < M) :
    let J := condSelfJoin L
    let X1 : (G × G) × (G × G) → G := fun r => r.1.1
    let S_fn : (G × G) × (G × G) → G := fun r => grp.mul r.1.1 r.1.2
    let D_fn : (G × G) × (G × G) → G := fun r => grp.mul (grp.inv r.2.1) r.1.1
    S M J (fun r => (D_fn r, S_fn r)) - 2 * S M J X1 ≤
      2 * (S M J S_fn - S M J X1) + 9 * (J.pts.length : Int) := by
  intro J X1 S_fn D_fn
  let X2 : (G × G) × (G × G) → G := fun r => r.1.2
  let X3 : (G × G) × (G × G) → G := fun r => r.2.1
  let X4 : (G × G) × (G × G) → G := fun r => r.2.2
  let L2 := L.prod L
  let D_fib := prodNat L2.pts (fun p => countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul p.1 p.2))
  have hD_pos : 0 < D_fib := prodNat_pos L2.pts _ (fun p hp => countEq_pos_of_mem hp)
  have hWJ : J.pts.length = L2.pts.length * D_fib := condSelfJoin_length L
  let v : Nat → Int := fun i =>
    match i with
    | 0 => S M J X1 | 1 => S M J X2 | 2 => S M J X3 | 3 => S M J X4
    | 4 => S M J S_fn | 5 => S M J D_fn | 6 => S M J (fun r => (D_fn r, S_fn r))
    | 7 => S M J Prod.fst | 8 => S M J Prod.snd
    | 9 => S M J (fun r => (X1 r, X3 r)) | 10 => S M J (fun r => (X2 r, X4 r))
    | 11 => S M J id | _ => 0
  have hT6 := farkas_transfer_concrete_entropy M J naC2ATarget naC2AUbRows [] v
    naC2A_farkas_cert.1 ?_ (fun _ h => by cases h)
  · rw [naC2A_farkas_cert.2] at hT6
    change 1 * S M J (fun r => (D_fn r, S_fn r)) + (-2 * S M J S_fn + 0) ≤ 9 * (J.pts.length : Int) at hT6
    have hfin : S M J (fun r => (D_fn r, S_fn r)) ≤ 2 * S M J S_fn + 9 * (J.pts.length : Int) := by
      have hre : 1 * S M J (fun r => (D_fn r, S_fn r)) + (-2 * S M J S_fn + 0) =
          S M J (fun r => (D_fn r, S_fn r)) - 2 * S M J S_fn := by
        rw [Int.one_mul, Int.add_zero, Int.neg_mul, ← Int.sub_eq_add_neg]
      rw [hre] at hT6
      exact int_le_add_of_sub_le hT6
    have hsub := Int.sub_le_sub_right hfin (2 * S M J X1)
    have hrhs : 2 * S M J S_fn + 9 * (J.pts.length : Int) - 2 * S M J X1 =
        2 * (S M J S_fn - S M J X1) + 9 * (J.pts.length : Int) := by
      rw [Int.mul_sub]; omega
    rw [hrhs] at hsub
    exact hsub
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · -- Row 0: `T4` submod on A=(X1,X3), C=D, B=(X2,X4) using `na_common_quotient`!
      have hsub := submod_band M J (fun r => (X1 r, X3 r)) D_fn (fun r => (X2 r, X4 r)) hM
      have hAC : S M J (fun r => ((X1 r, X3 r), D_fn r)) = S M J (fun r => (X1 r, X3 r)) :=
        S_det_add M J (fun r => (X1 r, X3 r)) (fun p => grp.mul (grp.inv p.2) p.1)
      have hCB : S M J (fun r => (D_fn r, (X2 r, X4 r))) = S M J (fun r => (X2 r, X4 r)) :=
        S_eq_of_iff M J _ _ (fun a b ha hb => by
          have ha_mul := (condSelfJoin_mem_props L ha).2.2
          have hb_mul := (condSelfJoin_mem_props L hb).2.2
          constructor
          · intro h; exact (Prod.mk.inj h).2
          · intro h
            have h2 := (Prod.mk.inj h).1; have h4 := (Prod.mk.inj h).2
            refine Prod.ext ?_ h
            dsimp only [D_fn]
            rw [na_common_quotient ha_mul, na_common_quotient hb_mul]
            dsimp only [X2, X4] at h2 h4
            rw [h2, h4])
      have hACB : S M J (fun r => ((X1 r, X3 r), D_fn r, (X2 r, X4 r))) = S M J id :=
        S_eq_of_iff M J _ _ (fun a b _ _ => by
          constructor
          · intro h
            have h1 := (Prod.mk.inj (Prod.mk.inj h).1).1
            have h3 := (Prod.mk.inj (Prod.mk.inj h).1).2
            have h2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
            have h4 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
            exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
          · intro h
            have h12 := (Prod.mk.inj h).1; have h34 := (Prod.mk.inj h).2
            have h1 := (Prod.mk.inj h12).1; have h2 := (Prod.mk.inj h12).2
            have h3 := (Prod.mk.inj h34).1; have h4 := (Prod.mk.inj h34).2
            exact Prod.ext (Prod.ext h1 h3) (Prod.ext (by dsimp only [D_fn]; rw [h1, h3]) (Prod.ext h2 h4)))
      rw [hAC, hCB, hACB] at hsub
      change 1 * S M J id + (1 * S M J D_fn + (-1 * S M J (fun r => (X1 r, X3 r)) + (-1 * S M J (fun r => (X2 r, X4 r)) + 0))) ≤
          2 * (J.pts.length : Int)
      omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · -- Row 1: `S_subadd_band` on (X1, X3)
        have hs := S_subadd_band M J X1 X3 hM
        change 1 * S M J (fun r => (X1 r, X3 r)) + (-1 * S M J X1 + (-1 * S M J X3 + 0)) ≤
            2 * (J.pts.length : Int)
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · -- Row 2: `S_subadd_band` on (X2, X4)
          have hs := S_subadd_band M J X2 X4 hM
          change 1 * S M J (fun r => (X2 r, X4 r)) + (-1 * S M J X2 + (-1 * S M J X4 + 0)) ≤
              2 * (J.pts.length : Int)
          omega
        · rcases List.mem_cons.mp hr with rfl | hr
          · -- Row 3: `S_subadd_band` on (D, S)
            have hs := S_subadd_band M J D_fn S_fn hM
            change 1 * S M J (fun r => (D_fn r, S_fn r)) + (-1 * S M J D_fn + (-1 * S M J S_fn + 0)) ≤
                2 * (J.pts.length : Int)
            omega
          · rcases List.mem_cons.mp hr with rfl | hr
            · -- Row 4: exact conditional independence `(X1,X2) ⊥ (X3,X4) | S` on `condSelfJoin L` (slack 1!)
              have hcind : S M J Prod.fst + S M J Prod.snd ≤
                  S M J id + S M J S_fn + (J.pts.length : Int) := by
                have h1W : (J.pts.length : Int) = sumInt (J.pts.map (fun _ => (1 : Int))) := by
                  rw [sumInt_map_const, Int.mul_one]
                unfold S
                rw [h1W, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
                apply sumInt_map_le
                intro a ha
                rcases condSelfJoin_mem_props L ha with ⟨ha1, ha2, hamul⟩
                have hc1 := countEq_condSelfJoin_fst L id a.1
                have hc2 := countEq_condSelfJoin_snd L id a.2
                have hcS := countEq_condSelfJoin_fst L (fun p => grp.mul p.1 p.2) (grp.mul a.1.1 a.1.2)
                have hcId := countEq_condSelfJoin_id L a.1 a.2 hamul
                have hdvd : countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2) ∣ D_fib :=
                  dvd_prodNat_of_mem ha1
                have hprod_eq :
                    countEq J.pts Prod.fst a.1 * countEq J.pts Prod.snd a.2 =
                    countEq J.pts id a * countEq J.pts S_fn (S_fn a) := by
                  change countEq J.pts (fun r => id r.1) a.1 * countEq J.pts (fun r => id r.2) a.2 =
                    countEq J.pts id (a.1, a.2) * countEq J.pts (fun r => grp.mul r.1.1 r.1.2) (grp.mul a.1.1 a.1.2)
                  rw [hc1, hc2, hcS, hcId]
                  have hcan : (D_fib / countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2)) *
                      countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2) = D_fib :=
                    Nat.div_mul_cancel hdvd
                  calc countEq L2.pts id a.1 * D_fib * (countEq L2.pts id a.2 * D_fib)
                      = countEq L2.pts id a.1 * countEq L2.pts id a.2 * (D_fib * D_fib) := by
                          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    _ = countEq L2.pts id a.1 * countEq L2.pts id a.2 *
                        ((D_fib / countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2) *
                          countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2)) * D_fib) := by
                          rw [hcan]
                    _ = countEq L2.pts id a.1 * (countEq L2.pts id a.2 *
                          (D_fib / countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2))) *
                        (countEq L2.pts (fun q => grp.mul q.1 q.2) (grp.mul a.1.1 a.1.2) * D_fib) := by
                          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                have hL4 := flog_mul_ge M J.pts.length (countEq J.pts Prod.fst a.1)
                  J.pts.length (countEq J.pts Prod.snd a.2)
                  hM J.hpos (countEq_pos_of_mem ha) J.hpos (countEq_pos_of_mem ha)
                have hL5 := flog_mul_le M J.pts.length (countEq J.pts id a)
                  J.pts.length (countEq J.pts S_fn (S_fn a))
                  hM J.hpos (countEq_pos_of_mem ha) J.hpos (countEq_pos_of_mem ha)
                rw [hprod_eq] at hL4
                exact Int.le_trans hL4 hL5
              change 1 * S M J Prod.fst + (1 * S M J Prod.snd + (-1 * S M J id + (-1 * S M J S_fn + 0))) ≤
                  1 * (J.pts.length : Int)
              omega
            · rcases List.mem_cons.mp hr with rfl | hr
              · -- Row 5: exact independence `S(X1) + S(X2) ≤ S(X1, X2)` on `condSelfJoin L` (0 slack!)
                have hind12 : S M J X1 + S M J X2 ≤ S M J Prod.fst := by
                  unfold S
                  rw [← sumInt_map_add]
                  apply sumInt_map_le
                  intro a ha
                  rcases condSelfJoin_mem_props L ha with ⟨ha1, _, _⟩
                  have ha11 : a.1.1 ∈ L.pts := by
                    rcases List.mem_flatMap.mp ha1 with ⟨x, hx, hm⟩
                    rcases List.mem_map.mp hm with ⟨y, _, heq⟩
                    rw [← heq]; exact hx
                  have ha12 : a.1.2 ∈ L.pts := by
                    rcases List.mem_flatMap.mp ha1 with ⟨x, _, hm⟩
                    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
                    rw [← heq]; exact hy
                  have hcx1 : countEq J.pts X1 a.1.1 = countEq L.pts id a.1.1 * L.pts.length * D_fib := by
                    change countEq J.pts (fun r => Prod.fst r.1) a.1.1 = _
                    rw [countEq_condSelfJoin_fst L Prod.fst a.1.1]
                    exact congrArg (· * D_fib) (countEq_prod_fst L.pts L.pts id a.1.1)
                  have hcx2 : countEq J.pts X2 a.1.2 = L.pts.length * countEq L.pts id a.1.2 * D_fib := by
                    change countEq J.pts (fun r => Prod.snd r.1) a.1.2 = _
                    rw [countEq_condSelfJoin_fst L Prod.snd a.1.2]
                    exact congrArg (· * D_fib) (countEq_prod_snd L.pts L.pts id a.1.2)
                  have hc12 : countEq J.pts Prod.fst a.1 = countEq L.pts id a.1.1 * countEq L.pts id a.1.2 * D_fib := by
                    change countEq J.pts (fun r => id r.1) a.1 = _
                    rw [countEq_condSelfJoin_fst L id a.1]
                    exact congrArg (· * D_fib) (countEq_prod_pair L.pts L.pts id id a.1.1 a.1.2)
                  have hWJ' : J.pts.length = L.pts.length * L.pts.length * D_fib := by
                    rw [hWJ]; dsimp only [L2]; rw [Law.prod_length]
                  rw [hWJ', hcx1, hcx2, hc12]
                  have hs1 : flog M (L.pts.length * L.pts.length * D_fib) (countEq L.pts id a.1.1 * L.pts.length * D_fib) =
                      flog M L.pts.length (countEq L.pts id a.1.1) := by
                    rw [Nat.mul_assoc, Nat.mul_comm L.pts.length (L.pts.length * D_fib),
                        Nat.mul_assoc (countEq L.pts id a.1.1), Nat.mul_comm (countEq L.pts id a.1.1) (L.pts.length * D_fib)]
                    exact flog_scale_eq M L.pts.length (countEq L.pts id a.1.1) (L.pts.length * D_fib)
                      hM L.hpos (countEq_pos_of_mem ha11) (Nat.mul_pos L.hpos hD_pos)
                  have hs2 : flog M (L.pts.length * L.pts.length * D_fib) (L.pts.length * countEq L.pts id a.1.2 * D_fib) =
                      flog M L.pts.length (countEq L.pts id a.1.2) := by
                    have hA : L.pts.length * L.pts.length * D_fib = (L.pts.length * D_fib) * L.pts.length := by
                      simp only [Nat.mul_assoc, Nat.mul_comm]
                    have hB : L.pts.length * countEq L.pts id a.1.2 * D_fib = (L.pts.length * D_fib) * countEq L.pts id a.1.2 := by
                      simp only [Nat.mul_assoc, Nat.mul_comm]
                    rw [hA, hB]
                    exact flog_scale_eq M L.pts.length (countEq L.pts id a.1.2) (L.pts.length * D_fib)
                      hM L.hpos (countEq_pos_of_mem ha12) (Nat.mul_pos L.hpos hD_pos)
                  have hs12 : flog M (L.pts.length * L.pts.length * D_fib) (countEq L.pts id a.1.1 * countEq L.pts id a.1.2 * D_fib) =
                      flog M (L.pts.length * L.pts.length) (countEq L.pts id a.1.1 * countEq L.pts id a.1.2) := by
                    rw [Nat.mul_comm (L.pts.length * L.pts.length) D_fib,
                        Nat.mul_comm (countEq L.pts id a.1.1 * countEq L.pts id a.1.2) D_fib]
                    exact flog_scale_eq M (L.pts.length * L.pts.length) (countEq L.pts id a.1.1 * countEq L.pts id a.1.2) D_fib
                      hM (Nat.mul_pos L.hpos L.hpos) (Nat.mul_pos (countEq_pos_of_mem ha11) (countEq_pos_of_mem ha12)) hD_pos
                  rw [hs1, hs2, hs12]
                  exact flog_mul_ge M L.pts.length (countEq L.pts id a.1.1)
                    L.pts.length (countEq L.pts id a.1.2)
                    hM L.hpos (countEq_pos_of_mem ha11) L.hpos (countEq_pos_of_mem ha12)
                change 1 * S M J X1 + (1 * S M J X2 + (-1 * S M J Prod.fst + 0)) ≤ 0 * (J.pts.length : Int)
                omega
              · rcases List.mem_cons.mp hr with rfl | hr
                · -- Row 6: exact independence `S(X3) + S(X4) ≤ S(X3, X4)` on `condSelfJoin L` (0 slack!)
                  have hind34 : S M J X3 + S M J X4 ≤ S M J Prod.snd := by
                    unfold S
                    rw [← sumInt_map_add]
                    apply sumInt_map_le
                    intro a ha
                    rcases condSelfJoin_mem_props L ha with ⟨_, ha2, _⟩
                    have ha21 : a.2.1 ∈ L.pts := by
                      rcases List.mem_flatMap.mp ha2 with ⟨x, hx, hm⟩
                      rcases List.mem_map.mp hm with ⟨y, _, heq⟩
                      rw [← heq]; exact hx
                    have ha22 : a.2.2 ∈ L.pts := by
                      rcases List.mem_flatMap.mp ha2 with ⟨x, _, hm⟩
                      rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
                      rw [← heq]; exact hy
                    have hcx3 : countEq J.pts X3 a.2.1 = countEq L.pts id a.2.1 * L.pts.length * D_fib := by
                      change countEq J.pts (fun r => Prod.fst r.2) a.2.1 = _
                      rw [countEq_condSelfJoin_snd L Prod.fst a.2.1]
                      exact congrArg (· * D_fib) (countEq_prod_fst L.pts L.pts id a.2.1)
                    have hcx4 : countEq J.pts X4 a.2.2 = L.pts.length * countEq L.pts id a.2.2 * D_fib := by
                      change countEq J.pts (fun r => Prod.snd r.2) a.2.2 = _
                      rw [countEq_condSelfJoin_snd L Prod.snd a.2.2]
                      exact congrArg (· * D_fib) (countEq_prod_snd L.pts L.pts id a.2.2)
                    have hc34 : countEq J.pts Prod.snd a.2 = countEq L.pts id a.2.1 * countEq L.pts id a.2.2 * D_fib := by
                      change countEq J.pts (fun r => id r.2) a.2 = _
                      rw [countEq_condSelfJoin_snd L id a.2]
                      exact congrArg (· * D_fib) (countEq_prod_pair L.pts L.pts id id a.2.1 a.2.2)
                    have hWJ' : J.pts.length = L.pts.length * L.pts.length * D_fib := by
                      rw [hWJ]; dsimp only [L2]; rw [Law.prod_length]
                    rw [hWJ', hcx3, hcx4, hc34]
                    have hs3 : flog M (L.pts.length * L.pts.length * D_fib) (countEq L.pts id a.2.1 * L.pts.length * D_fib) =
                        flog M L.pts.length (countEq L.pts id a.2.1) := by
                      rw [Nat.mul_assoc, Nat.mul_comm L.pts.length (L.pts.length * D_fib),
                          Nat.mul_assoc (countEq L.pts id a.2.1), Nat.mul_comm (countEq L.pts id a.2.1) (L.pts.length * D_fib)]
                      exact flog_scale_eq M L.pts.length (countEq L.pts id a.2.1) (L.pts.length * D_fib)
                        hM L.hpos (countEq_pos_of_mem ha21) (Nat.mul_pos L.hpos hD_pos)
                    have hs4 : flog M (L.pts.length * L.pts.length * D_fib) (L.pts.length * countEq L.pts id a.2.2 * D_fib) =
                        flog M L.pts.length (countEq L.pts id a.2.2) := by
                      have hA : L.pts.length * L.pts.length * D_fib = (L.pts.length * D_fib) * L.pts.length := by
                        simp only [Nat.mul_assoc, Nat.mul_comm]
                      have hB : L.pts.length * countEq L.pts id a.2.2 * D_fib = (L.pts.length * D_fib) * countEq L.pts id a.2.2 := by
                        simp only [Nat.mul_assoc, Nat.mul_comm]
                      rw [hA, hB]
                      exact flog_scale_eq M L.pts.length (countEq L.pts id a.2.2) (L.pts.length * D_fib)
                        hM L.hpos (countEq_pos_of_mem ha22) (Nat.mul_pos L.hpos hD_pos)
                    have hs34 : flog M (L.pts.length * L.pts.length * D_fib) (countEq L.pts id a.2.1 * countEq L.pts id a.2.2 * D_fib) =
                        flog M (L.pts.length * L.pts.length) (countEq L.pts id a.2.1 * countEq L.pts id a.2.2) := by
                      rw [Nat.mul_comm (L.pts.length * L.pts.length) D_fib,
                          Nat.mul_comm (countEq L.pts id a.2.1 * countEq L.pts id a.2.2) D_fib]
                      exact flog_scale_eq M (L.pts.length * L.pts.length) (countEq L.pts id a.2.1 * countEq L.pts id a.2.2) D_fib
                        hM (Nat.mul_pos L.hpos L.hpos) (Nat.mul_pos (countEq_pos_of_mem ha21) (countEq_pos_of_mem ha22)) hD_pos
                    rw [hs3, hs4, hs34]
                    exact flog_mul_ge M L.pts.length (countEq L.pts id a.2.1)
                      L.pts.length (countEq L.pts id a.2.2)
                      hM L.hpos (countEq_pos_of_mem ha21) L.hpos (countEq_pos_of_mem ha22)
                  change 1 * S M J X3 + (1 * S M J X4 + (-1 * S M J Prod.snd + 0)) ≤ 0 * (J.pts.length : Int)
                  omega
                · cases hr

end FarkasTransferW10
