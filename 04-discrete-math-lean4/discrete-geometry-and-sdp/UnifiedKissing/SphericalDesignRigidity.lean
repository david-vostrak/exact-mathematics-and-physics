-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LowDimAnd4D
import Kissing8E8
import Kissing24Leech

namespace UnifiedKissing

/-!
# Choice-Free Bannai–Sloane / Delsarte–Goethals–Seidel Spherical-Design and Antipodality Rigidity (`SphericalDesignRigidity`)

Proves over **every** linearly ordered commutative ring `O : ORing R` (zero `Mathlib`,
zero `Classical.choice`, zero `sorry`, zero `native_decide`):

1. **General Tight Delsarte Complementary-Slackness Theorem (`delsarte_tight_rigidity_oring`):**
   Whenever a Delsarte certificate `F(t) = c₀ + ∑_{k=1}^m c_k Q_k^{(d)}(t)` with `F(1) = c₀ M`
   and `F(t) ≤ 0` on `[-1, 1/2]` is attained (`|X| = M`), every positive-coefficient harmonic
   tensor sum `∑_{y ∈ X} H_k(y)` vanishes identically, every pointwise Gegenbauer sum
   `∑_{y ∈ X} Q_k^{(d)}(⟨x, y⟩)` vanishes at every unit `x ∈ S^{d-1}(R)`, and every distinct pair
   `x ≠ y ∈ X` satisfies `F(⟨x, y⟩) = 0`.
2. **Exact Antipodality, Spherical Design, and Pointwise Distance-Distribution Rigidity:**
   - **`d = 2, |X| = 6` (`bannai_sloane_d2_oring`):** spherical 5-design, spectrum
     `2⟨x, y⟩ ∈ {-2, -1, 1}`, pointwise counts `(1, 2, 2)`, exact antipodality `-x ∈ X`, and
     exact field criterion `kissing2_attained_iff_sqrt3_ofield` (`∃ X, |X| = 6 ↔ ∃ s, s² = 3`).
   - **`d = 8, |X| = 240` (`bannai_sloane_e8_oring`):** spherical 7-design, spectrum
     `2⟨x, y⟩ ∈ {-2, -1, 0, 1}`, pointwise counts `(1, 56, 126, 56)`, exact antipodality `-x ∈ X`.
   - **`d = 24, |X| = 196,560` (`bannai_sloane_leech24_oring`):** spherical 11-design, spectrum
     `4⟨x, y⟩ ∈ {-4, -2, -1, 0, 1, 2}`, pointwise counts `(1, 4600, 47104, 93150, 47104, 4600)`,
     exact antipodality `-x ∈ X`.
3. **Integral Even-Lattice Generation Corollaries:**
   - `e8_optimal_zspan_even_integral_oring`: `2⟨u, v⟩ ∈ ℤ`, `⟨u, u⟩ ∈ ℤ_{\ge 0}`, and
     `u ≠ 0 → ⟨u, u⟩ ≥ 1` for all `u, v ∈ ℤX` (`|X| = 240`).
   - `leech24_optimal_zspan_even_integral_oring`: `4⟨u, v⟩ ∈ ℤ`, `2⟨u, u⟩ ∈ ℤ_{\ge 0}`, and
     `u ≠ 0 → 2⟨u, u⟩ ≥ 1` for all `u, v ∈ ℤX` (`|X| = 196,560`).

Scope note: This module proves first-step spherical-design and antipodality rigidity
(exact inner-product spectrum, pointwise distance distribution, antipodality, spherical
5/7/11-design strength, and integral even `ℤ`-span). Uniqueness up to orthogonal isometry,
unimodularity/rank of `ℤX`, and the rootless Leech minimum (`2⟨u, u⟩ ≥ 2`; only `≥ 1` is
proved above) are not formalised in this file.
-/

-- ============================================================================
-- Section 1: Exact Off-Diagonal Split & Tight Delsarte Complementary Slackness
-- ============================================================================

/-- Symmetric off-diagonal double sum `2 ∑_{i < j} f(L[i], L[j])`. -/
def offDiagSum {R α : Type} (C : CRing R) (f : α → α → R) : List α → R
  | [] => C.zero
  | x :: xs => C.add (C.rNMul 2 (C.rSumL (fun y => f x y) xs)) (offDiagSum C f xs)

theorem rSumL_double_eq_diag_add_offDiag {R α : Type} (C : CRing R) (f : α → α → R)
    (hsym : ∀ a b, f a b = f b a) :
    ∀ L : List α,
      C.rSumL (fun x => C.rSumL (fun y => f x y) L) L =
      C.add (C.rSumL (fun x => f x x) L) (offDiagSum C f L)
  | [] => (C.zero_add C.zero).symm
  | x :: xs => by
      simp only [CRing.rSumL, offDiagSum]
      have hcol : C.rSumL (fun a => f a x) xs = C.rSumL (fun y => f x y) xs :=
        C.rSumL_congr _ _ xs (fun a _ => hsym a x)
      rw [C.rSumL_add, hcol, rSumL_double_eq_diag_add_offDiag C f hsym xs]
      have h2 : C.rNMul 2 (C.rSumL (fun y => f x y) xs) =
          C.add (C.rSumL (fun y => f x y) xs) (C.rSumL (fun y => f x y) xs) := by
        show C.add (C.add C.zero _) _ = _; rw [C.zero_add]
      rw [h2]
      let env : Nat → R := fun
        | 0 => f x x | 1 => C.rSumL (fun y => f x y) xs
        | 2 => C.rSumL (fun a => f a a) xs | _ => offDiagSum C f xs
      have hnorm :
          pMerge (pMerge (pVar 0) (pVar 1)) (pMerge (pVar 1) (pMerge (pVar 2) (pVar 3))) =
          pMerge (pMerge (pVar 0) (pVar 2)) (pMerge (pMerge (pVar 1) (pVar 1)) (pVar 3)) := rfl
      have h := cring_norm_eq C env _ _ hnorm
      simp only [evalNorm_pMerge, evalNorm_pVar] at h
      exact h

theorem offDiagSum_nonpos {R α : Type} (O : ORing R) (f : α → α → R) :
    ∀ L : List α, L.Pairwise (fun a b => O.le (f a b) O.zero) →
      O.le (offDiagSum O.toCRing f L) O.zero
  | [], _ => O.le_refl O.zero
  | x :: xs, hP => by
      cases hP with
      | cons hx hxs =>
        simp only [offDiagSum]
        have hrow : O.le (O.toCRing.rSumL (fun y => f x y) xs) O.zero :=
          O.rSumL_nonpos (fun y => f x y) xs hx
        have h2row : O.le (O.toCRing.rNMul 2 (O.toCRing.rSumL (fun y => f x y) xs)) O.zero := by
          have h := O.rNMul_le_rNMul_left 2 hrow
          rw [O.toCRing.rNMul_of_zero] at h; exact h
        have hrest := offDiagSum_nonpos O f xs hxs
        have hsum := O.add_le_add h2row hrest
        rw [O.zero_add] at hsum; exact hsum

theorem offDiagSum_eq_zero_pairwise {R α : Type} (O : ORing R) (f : α → α → R) :
    ∀ L : List α, L.Pairwise (fun a b => O.le (f a b) O.zero) →
      offDiagSum O.toCRing f L = O.zero →
      L.Pairwise (fun a b => f a b = O.zero)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hP, h0 => by
      cases hP with
      | cons hx hxs =>
        simp only [offDiagSum] at h0
        have hrow : O.le (O.toCRing.rSumL (fun y => f x y) xs) O.zero :=
          O.rSumL_nonpos (fun y => f x y) xs hx
        have h2row : O.le (O.toCRing.rNMul 2 (O.toCRing.rSumL (fun y => f x y) xs)) O.zero := by
          have h := O.rNMul_le_rNMul_left 2 hrow
          rw [O.toCRing.rNMul_of_zero] at h; exact h
        have hrest := offDiagSum_nonpos O f xs hxs
        have ⟨h2zero, hrest0⟩ := O.eq_zero_of_add_eq_zero_of_nonpos h2row hrest h0
        have hrow0 : O.toCRing.rSumL (fun y => f x y) xs = O.zero :=
          O.rNMul_eq_zero_of_pos (by decide) h2zero
        have hx0 := O.rSumL_eq_zero_of_nonpos (fun y => f x y) xs hx hrow0
        exact List.Pairwise.cons hx0 (offDiagSum_eq_zero_pairwise O f xs hxs hrest0)

theorem gegenSumGo_eq_zero_each {R : Type} (O : ORing R) (d : Nat) (hd : 2 ≤ d)
    (X : List (Fin d → R)) (hX : ∀ x ∈ X, O.toCRing.dot d x x = O.one) :
    ∀ (k : Nat) (cs : List Nat),
      O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
        gegenSumGo O.toCRing d k cs (O.toCRing.dot d x y)) X) X = O.zero →
      ∀ (j : Nat) (hj : j < cs.length), 0 < cs[j] →
        O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
          gegenQ O.toCRing d (k + j) (O.toCRing.dot d x y)) X) X = O.zero
  | _, [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k, c :: cs, h0, j, hj, hpos => by
      simp only [gegenSumGo] at h0
      have hsplit : O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
            O.add (O.toCRing.rNMul c (gegenQ O.toCRing d k (O.toCRing.dot d x y)))
                  (gegenSumGo O.toCRing d (k + 1) cs (O.toCRing.dot d x y))) X) X =
          O.add
            (O.toCRing.rNMul c (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
              gegenQ O.toCRing d k (O.toCRing.dot d x y)) X) X))
            (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
              gegenSumGo O.toCRing d (k + 1) cs (O.toCRing.dot d x y)) X) X) := by
        rw [O.toCRing.rSumL_congr _ _ X (fun x _ => O.toCRing.rSumL_add _ _ X),
            O.toCRing.rSumL_add]
        congr 1
        rw [← O.toCRing.rSumL_rNMul]
        exact O.toCRing.rSumL_congr _ _ X (fun x _ => O.toCRing.rSumL_rNMul c _ X)
      rw [hsplit] at h0
      have ⟨hc0, hcs0⟩ := O.eq_zero_of_add_eq_zero_of_nonneg
        (O.rNMul_nonneg c (gegenbauer_psd_oring O d k hd X hX))
        (gegenSumGo_psd O d hd X hX (k + 1) cs) h0
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        exact O.rNMul_eq_zero_of_pos hpos hc0
      | succ j' =>
        have hkj : k + (j' + 1) = (k + 1) + j' := by omega
        rw [hkj]
        exact gegenSumGo_eq_zero_each O d hd X hX (k + 1) cs hcs0 j' (Nat.lt_of_succ_lt_succ hj) hpos

/-- Helper: lift symmetric `Pairwise R L` to `∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b`. -/
theorem pairwise_mem_ne {α : Type} {P : α → α → Prop}
    (hsym : ∀ a b, P a b → P b a) :
    ∀ L : List α, L.Pairwise P → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → P a b
  | [], _, _, ha, _, _, _ => by cases ha
  | x :: xs, hP, a, ha, b, hb, hab => by
      cases hP with
      | cons hx hxs =>
        rcases List.mem_cons.mp ha with rfl | ha'
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hx b hb'
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact hsym b a (hx a ha')
          · exact pairwise_mem_ne hsym xs hxs a ha' b hb' hab

/-- **Universal Tight Delsarte Rigidity Theorem over Every `ORing R`:**
    Whenever a kissing configuration `X ⊂ S^{d-1}(R)` attains the Delsarte bound `X.length = M`:
    1. Every distinct pair `x ≠ y ∈ X` is a root of the certificate polynomial: `F(⟨x, y⟩) = 0`.
    2. For every degree `k = j + 1` with `tail[j] > 0`:
       - the harmonic tensor sum vanishes identically: `∀ f, ∑_{y ∈ X} H_k(y)(f) = 0`, and
       - the pointwise Gegenbauer sum vanishes at every unit `x ∈ S^{d-1}(R)`:
         `∑_{y ∈ X} Q_k^{(d)}(⟨x, y⟩) = 0`. -/
theorem delsarte_tight_rigidity_oring {R : Type} (O : ORing R) (d : Nat) (hd : 2 ≤ d)
    (c0 M : Nat) (tail : List Nat) (F : R → R)
    (hExp : ∀ t : R, F t = gegenSum O.toCRing d (c0 :: tail) t)
    (hDiag : F O.one = O.toCRing.rNMul (c0 * M) O.one)
    (hNonpos : ∀ t : R, O.le O.zero (O.add t O.one) → O.le (O.toCRing.rZMul 2 t) O.one → O.le (F t) O.zero)
    (X : List (Fin d → R)) (hK : IsUnitKissingRing d O X) (hTight : X.length = M) :
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → F (O.toCRing.dot d x y) = O.zero) ∧
    (∀ (j : Nat) (hj : j < tail.length), 0 < tail[j] →
      (∀ f : Fin (j + 1) → Fin d,
        O.toCRing.rSumL (fun y => harmTensor O.toCRing d (j + 1) y f) X = O.zero) ∧
      (∀ x : Fin d → R, O.toCRing.dot d x x = O.one →
        O.toCRing.rSumL (fun y => gegenQ O.toCRing d (j + 1) (O.toCRing.dot d x y)) X = O.zero)) := by
  let C := O.toCRing
  let f : (Fin d → R) → (Fin d → R) → R := fun a b => F (C.dot d a b)
  have hsym : ∀ a b, f a b = f b a := fun a b => by dsimp only [f]; rw [C.dot_comm]
  have hL : C.rSumL (fun x => C.rSumL (fun y => f x y) X) X =
      C.add (C.rNMul (c0 * (M * M)) O.one)
            (C.rSumL (fun x => C.rSumL (fun y =>
              gegenSumGo C d 1 tail (C.dot d x y)) X) X) := by
    rw [C.rSumL_congr _ _ X (fun x _ => C.rSumL_congr _ _ X (fun y _ => hExp _))]
    simp only [gegenSum, gegenSumGo, gegenQ]
    rw [C.rSumL_congr _ _ X (fun x _ => C.rSumL_add _ _ X), C.rSumL_add]
    congr 1
    rw [C.rSumL_congr _ (fun _ => C.rNMul X.length (C.rNMul c0 O.one)) X
          (fun _ _ => C.rSumL_const _ X),
        C.rSumL_const, ← C.rNMul_mul_left, ← C.rNMul_mul_left, hTight]
    congr 1; rw [Nat.mul_comm c0]
  have hR : C.rSumL (fun x => C.rSumL (fun y => f x y) X) X =
      C.add (C.rNMul (c0 * (M * M)) O.one) (offDiagSum C f X) := by
    rw [rSumL_double_eq_diag_add_offDiag C f hsym X]
    congr 1
    rw [C.rSumL_congr _ (fun _ => C.rNMul (c0 * M) O.one) X (fun x hx => by
          dsimp only [f]; rw [hK.1 x hx, hDiag]),
        C.rSumL_const, ← C.rNMul_mul_left, hTight]
    congr 1
    rw [Nat.mul_comm M (c0 * M), Nat.mul_assoc]
  have heq : C.rSumL (fun x => C.rSumL (fun y => gegenSumGo C d 1 tail (C.dot d x y)) X) X =
      offDiagSum C f X := C.add_left_cancel (hL.symm.trans hR)
  have hoff_np : X.Pairwise (fun a b => O.le (f a b) O.zero) := by
    have hmem : ∀ a b, a ∈ X → b ∈ X → O.le (C.rZMul 2 (C.dot d a b)) O.one → O.le (f a b) O.zero :=
      fun a b ha hb h2 => hNonpos (C.dot d a b) (O.unit_dot_add_one_nonneg d a b (hK.1 a ha) (hK.1 b hb)) h2
    clear hL hR heq hTight
    induction X with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      cases hK.2 with
      | cons ha has =>
        refine List.Pairwise.cons (fun b hb => hmem a b List.mem_cons_self (List.mem_cons_of_mem a hb) (ha b hb)) ?_
        exact ih ⟨fun x hx => hK.1 x (List.mem_cons_of_mem a hx), has⟩
          (fun x y hx hy => hmem x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
  have htail_nn := gegenSumGo_psd O d hd X hK.1 1 tail
  have hoff_le := offDiagSum_nonpos O f X hoff_np
  have htail_zero : C.rSumL (fun x => C.rSumL (fun y => gegenSumGo C d 1 tail (C.dot d x y)) X) X = O.zero :=
    O.le_antisymm _ _ (heq ▸ hoff_le) htail_nn
  have hoff_zero : offDiagSum C f X = O.zero := heq.symm.trans htail_zero
  have hpw0 : X.Pairwise (fun a b => f a b = O.zero) :=
    offDiagSum_eq_zero_pairwise O f X hoff_np hoff_zero
  refine ⟨pairwise_mem_ne (fun a b h => by rw [C.dot_comm]; exact h) X hpw0, ?_⟩
  intro j hj hpos
  have hq0 := gegenSumGo_eq_zero_each O d hd X hK.1 1 tail htail_zero j hj hpos
  have h1j : 1 + j = j + 1 := Nat.add_comm 1 j
  rw [h1j] at hq0
  exact harmTensor_sum_zero_of_gegenbauer_zero O d (j + 1) hd X hK.1 hq0

-- ============================================================================
-- Section 2: Scaled Gegenbauer Evaluation, Bucket Counting & Antipodality
-- ============================================================================

/-- Decidable equality check returning `Bool` using `O.decEq`. -/
def eqBool {R : Type} (O : ORing R) (a b : R) : Bool :=
  match O.decEq a b with
  | isTrue _ => true
  | isFalse _ => false

theorem eqBool_eq_true_iff {R : Type} (O : ORing R) (a b : R) :
    eqBool O a b = true ↔ a = b := by
  unfold eqBool
  cases O.decEq a b with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

/-- Constructive count of vectors `y ∈ X` satisfying `scale * ⟨x, y⟩ = target`. -/
def countScaledDot {R : Type} (O : ORing R) (d : Nat) (scale target : Int)
    (x : Fin d → R) (X : List (Fin d → R)) : Nat :=
  (X.filter (fun y => eqBool O (O.toCRing.rZMul scale (O.toCRing.dot d x y)) (O.toCRing.ofInt target))).length

/-- Sum of an integer list. -/
def intListSum : List Int → Int
  | [] => 0
  | z :: zs => z + intListSum zs

/-- Sum of a natural-number list. -/
def natListSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + natListSum ns

theorem countScaledDot_cons_eq {R : Type} (O : ORing R) (d : Nat) (scale t : Int)
    (x y : Fin d → R) (ys : List (Fin d → R))
    (h : O.toCRing.rZMul scale (O.toCRing.dot d x y) = O.toCRing.ofInt t) :
    countScaledDot O d scale t x (y :: ys) = countScaledDot O d scale t x ys + 1 := by
  unfold countScaledDot
  have hb : eqBool O (O.toCRing.rZMul scale (O.toCRing.dot d x y)) (O.toCRing.ofInt t) = true :=
    (eqBool_eq_true_iff O _ _).mpr h
  simp only [List.filter, hb, List.length_cons]

theorem countScaledDot_cons_ne {R : Type} (O : ORing R) (d : Nat) (scale t : Int)
    (x y : Fin d → R) (ys : List (Fin d → R))
    (h : O.toCRing.rZMul scale (O.toCRing.dot d x y) ≠ O.toCRing.ofInt t) :
    countScaledDot O d scale t x (y :: ys) = countScaledDot O d scale t x ys := by
  unfold countScaledDot
  have hb : eqBool O (O.toCRing.rZMul scale (O.toCRing.dot d x y)) (O.toCRing.ofInt t) = false := by
    cases hb' : eqBool O (O.toCRing.rZMul scale (O.toCRing.dot d x y)) (O.toCRing.ofInt t)
    · rfl
    · exact absurd ((eqBool_eq_true_iff O _ _).mp hb') h
  simp only [List.filter, hb]

/-- Partition identity: if every `y ∈ X` has `scale * ⟨x, y⟩ ∈ targets` (pairwise distinct `Int`),
    then the bucket counts sum to `X.length`. -/
theorem sum_countScaledDot_eq_length {R : Type} (O : ORing R) (d : Nat) (scale : Int)
    (targets : List Int) (hnd : targets.Pairwise (· ≠ ·)) (x : Fin d → R) :
    ∀ X : List (Fin d → R),
      (∀ y ∈ X, ∃ t ∈ targets, O.toCRing.rZMul scale (O.toCRing.dot d x y) = O.toCRing.ofInt t) →
      natListSum (targets.map (fun t => countScaledDot O d scale t x X)) = X.length
  | [], _ => by
      clear hnd
      induction targets with
      | nil => rfl
      | cons _ ts ih =>
        show 0 + natListSum (ts.map (fun t => countScaledDot O d scale t x [])) = 0
        rw [Nat.zero_add]; exact ih (fun _ h => nomatch h)
  | y :: ys, hmem => by
      have ⟨t0, ht0, heq0⟩ := hmem y List.mem_cons_self
      have ih := sum_countScaledDot_eq_length O d scale targets hnd x ys
        (fun z hz => hmem z (List.mem_cons_of_mem y hz))
      have hstep : ∀ (L : List Int), L.Pairwise (· ≠ ·) →
          natListSum (L.map (fun t => countScaledDot O d scale t x (y :: ys))) =
          natListSum (L.map (fun t => countScaledDot O d scale t x ys)) + (if t0 ∈ L then 1 else 0) := by
        intro L hL
        induction L with
        | nil => simp [natListSum]
        | cons a as iha =>
          cases hL with
          | cons ha has =>
            simp only [List.map, natListSum]
            by_cases hat : a = t0
            · rw [hat]
              have hnot : t0 ∉ as := fun hm => ha t0 hm hat
              rw [countScaledDot_cons_eq O d scale t0 x y ys heq0, iha has]
              simp only [List.mem_cons, true_or, ↓reduceIte, hnot]
              omega
            · have hne : O.toCRing.rZMul scale (O.toCRing.dot d x y) ≠ O.toCRing.ofInt a := by
                rw [heq0]; intro he; exact hat (O.ofInt_inj he).symm
              rw [countScaledDot_cons_ne O d scale a x y ys hne, iha has]
              have hmem_iff : (t0 ∈ a :: as) ↔ (t0 ∈ as) := by
                simp only [List.mem_cons, Ne.symm hat, false_or]
              by_cases htas : t0 ∈ as
              · have htcons : t0 ∈ a :: as := hmem_iff.mpr htas
                simp only [htas, htcons, ↓reduceIte]; omega
              · have htcons : t0 ∉ a :: as := fun h => htas (hmem_iff.mp h)
                simp only [htas, htcons, ↓reduceIte]; omega
      rw [hstep targets hnd, ih]
      simp only [ht0, ↓reduceIte, List.length_cons]

/-- Bucket evaluation identity: if every `y ∈ X` lands in `targets` and `mult * g(r) = vals(t)`
    whenever `scale * r = t`, then `mult * ∑_{y ∈ X} g(⟨x, y⟩) = ofInt (∑_{t ∈ targets} count(t) * vals(t))`. -/
theorem rSumL_eq_ofInt_bucket_sum {R : Type} (O : ORing R) (d : Nat) (scale mult : Int)
    (targets : List Int) (hnd : targets.Pairwise (· ≠ ·))
    (g : R → R) (vals : Int → Int)
    (hval : ∀ t ∈ targets, ∀ r : R,
      O.toCRing.rZMul scale r = O.toCRing.ofInt t → O.toCRing.rZMul mult (g r) = O.toCRing.ofInt (vals t))
    (x : Fin d → R) :
    ∀ X : List (Fin d → R),
      (∀ y ∈ X, ∃ t ∈ targets, O.toCRing.rZMul scale (O.toCRing.dot d x y) = O.toCRing.ofInt t) →
      O.toCRing.rZMul mult (O.toCRing.rSumL (fun y => g (O.toCRing.dot d x y)) X) =
      O.toCRing.ofInt (intListSum (targets.map (fun t => (countScaledDot O d scale t x X : Int) * vals t)))
  | [], _ => by
      rw [CRing.rSumL, O.toCRing.rZMul_of_zero]
      have hz : ∀ L : List Int, intListSum (L.map (fun t => (countScaledDot O d scale t x [] : Int) * vals t)) = 0 := by
        intro L; induction L with
        | nil => rfl
        | cons _ ts ih =>
          show (0 : Int) * _ + intListSum (ts.map _) = 0
          rw [ih]; omega
      rw [hz targets]; rfl
  | y :: ys, hmem => by
      have ⟨t0, ht0, heq0⟩ := hmem y List.mem_cons_self
      have ih := rSumL_eq_ofInt_bucket_sum O d scale mult targets hnd g vals hval x ys
        (fun z hz => hmem z (List.mem_cons_of_mem y hz))
      have hstep : ∀ (L : List Int), L.Pairwise (· ≠ ·) →
          intListSum (L.map (fun t => (countScaledDot O d scale t x (y :: ys) : Int) * vals t)) =
          intListSum (L.map (fun t => (countScaledDot O d scale t x ys : Int) * vals t)) +
            (if t0 ∈ L then vals t0 else 0) := by
        intro L hL
        induction L with
        | nil => simp [intListSum]
        | cons a as iha =>
          cases hL with
          | cons ha has =>
            simp only [List.map, intListSum]
            by_cases hat : a = t0
            · rw [hat]
              have hnot : t0 ∉ as := fun hm => ha t0 hm hat
              rw [countScaledDot_cons_eq O d scale t0 x y ys heq0, iha has]
              simp only [List.mem_cons, true_or, ↓reduceIte, hnot, Int.natCast_add, Int.natCast_one]
              rw [Int.add_mul, Int.one_mul]; omega
            · have hne : O.toCRing.rZMul scale (O.toCRing.dot d x y) ≠ O.toCRing.ofInt a := by
                rw [heq0]; intro he; exact hat (O.ofInt_inj he).symm
              rw [countScaledDot_cons_ne O d scale a x y ys hne, iha has]
              have hmem_iff : (t0 ∈ a :: as) ↔ (t0 ∈ as) := by
                simp only [List.mem_cons, Ne.symm hat, false_or]
              by_cases htas : t0 ∈ as
              · have htcons : t0 ∈ a :: as := hmem_iff.mpr htas
                simp only [htas, htcons, ↓reduceIte]; omega
              · have htcons : t0 ∉ a :: as := fun h => htas (hmem_iff.mp h)
                simp only [htas, htcons, ↓reduceIte]; omega
      rw [hstep targets hnd]
      simp only [ht0, ↓reduceIte]
      rw [CRing.rSumL, O.toCRing.rZMul_add_right, ih, hval t0 ht0 (O.toCRing.dot d x y) heq0,
          O.toCRing.ofInt_add, O.add_comm]

/-- For any kissing configuration `X`, every `x ∈ X` has `countScaledDot O d scale scale x X = 1`
    (only `y = x` attains `⟨x, y⟩ = 1`). -/
theorem countScaledDot_self_eq_one {R : Type} (O : ORing R) (d : Nat) (scale : Int) (hs : 0 < scale)
    (X : List (Fin d → R)) (hK : IsUnitKissingRing d O X) (x : Fin d → R) (hx : x ∈ X) :
    countScaledDot O d scale scale x X = 1 := by
  have hne_dot : ∀ y ∈ X, y ≠ x → O.toCRing.rZMul scale (O.toCRing.dot d x y) ≠ O.toCRing.ofInt scale := by
    intro y hy hyx heq
    have h2le : O.le (O.toCRing.rZMul 2 (O.toCRing.dot d x y)) O.one :=
      pairwise_mem_ne (fun a b h => by rw [O.toCRing.dot_comm]; exact h) X hK.2 x hx y hy (Ne.symm hyx)
    have hmul : O.le (O.toCRing.rZMul (2 * scale) (O.toCRing.dot d x y)) (O.toCRing.ofInt scale) := by
      have h1 := O.mul_le_mul_of_nonneg_left (O.ofInt_nonneg scale (by omega)) h2le
      rw [O.toCRing.mul_one, O.toCRing.ofInt_mul, ← O.toCRing.rZMul_mul_left, Int.mul_comm scale 2] at h1
      exact h1
    rw [O.toCRing.rZMul_mul_left, heq] at hmul
    have h2s : O.toCRing.rZMul 2 (O.toCRing.ofInt scale) = O.toCRing.ofInt (2 * scale) := by
      unfold CRing.ofInt; rw [← O.toCRing.rZMul_mul_left]
    rw [h2s] at hmul
    have hle := O.ofInt_le_iff.mp hmul
    omega
  have hnodup := isUnitKissingRing_nodup d O X hK
  have hx_eq : O.toCRing.rZMul scale (O.toCRing.dot d x x) = O.toCRing.ofInt scale := by
    rw [hK.1 x hx]; rfl
  have hzero : ∀ L : List (Fin d → R), x ∉ L →
      (∀ y ∈ L, y ≠ x → O.toCRing.rZMul scale (O.toCRing.dot d x y) ≠ O.toCRing.ofInt scale) →
      countScaledDot O d scale scale x L = 0 := by
    intro L hxL hne
    induction L with
    | nil => rfl
    | cons a as ih =>
      have hax : a ≠ x := fun h => hxL (h ▸ List.mem_cons_self)
      have hxas : x ∉ as := fun h => hxL (List.mem_cons_of_mem a h)
      rw [countScaledDot_cons_ne O d scale scale x a as (hne a List.mem_cons_self hax),
          ih hxas (fun y hy => hne y (List.mem_cons_of_mem a hy))]
  have hone : ∀ L : List (Fin d → R), L.Pairwise (· ≠ ·) → x ∈ L →
      (∀ y ∈ L, y ≠ x → O.toCRing.rZMul scale (O.toCRing.dot d x y) ≠ O.toCRing.ofInt scale) →
      countScaledDot O d scale scale x L = 1 := by
    intro L hL hxL hne
    induction L with
    | nil => cases hxL
    | cons a as ih =>
      cases hL with
      | cons ha has =>
        rcases List.mem_cons.mp hxL with rfl | hxas
        · have hnot : x ∉ as := fun hm => ha x hm rfl
          rw [countScaledDot_cons_eq O d scale scale x x as hx_eq,
              hzero as hnot (fun y hy => hne y (List.mem_cons_of_mem x hy))]
        · have hax : a ≠ x := ha x hxas
          rw [countScaledDot_cons_ne O d scale scale x a as (hne a List.mem_cons_self hax),
              ih has hxas (fun y hy => hne y (List.mem_cons_of_mem a hy))]
  exact hone X hnodup hx hne_dot

/-- Exact antipodality from `countScaledDot O d scale (-scale) x X = 1`:
    if `scale > 0` and the antipodal bucket has count `1`, then `-x ∈ X`. -/
theorem antipode_mem_of_count_neg_eq_one {R : Type} (O : ORing R) (d : Nat) (scale : Int) (hs : 0 < scale)
    (X : List (Fin d → R)) (hU : ∀ y ∈ X, O.toCRing.dot d y y = O.one)
    (x : Fin d → R) (hx : O.toCRing.dot d x x = O.one)
    (hcnt : countScaledDot O d scale (-scale) x X = 1) :
    (fun i => O.neg (x i)) ∈ X := by
  unfold countScaledDot at hcnt
  cases hf : X.filter (fun y => eqBool O (O.toCRing.rZMul scale (O.toCRing.dot d x y)) (O.toCRing.ofInt (-scale))) with
  | nil => rw [hf] at hcnt; cases hcnt
  | cons y ys =>
    have hy_mem : y ∈ X.filter (fun z => eqBool O (O.toCRing.rZMul scale (O.toCRing.dot d x z)) (O.toCRing.ofInt (-scale))) := by
      rw [hf]; exact List.mem_cons_self
    have ⟨hyX, hyb⟩ := List.mem_filter.mp hy_mem
    have hsc := (eqBool_eq_true_iff O _ _).mp hyb
    have hdot_neg : O.toCRing.dot d x y = O.neg O.one := by
      have hsub : O.toCRing.rZMul scale (O.add (O.toCRing.dot d x y) O.one) = O.zero := by
        rw [O.toCRing.rZMul_add_right, hsc]
        show O.add (O.toCRing.ofInt (-scale)) (O.toCRing.ofInt scale) = O.zero
        rw [O.toCRing.ofInt_neg, O.toCRing.neg_add]
      have hpos : 0 < scale.toNat := by omega
      have hnm : O.toCRing.rNMul scale.toNat (O.add (O.toCRing.dot d x y) O.one) = O.zero := by
        have hcast : (scale.toNat : Int) = scale := Int.toNat_of_nonneg (by omega)
        rw [← O.toCRing.rZMul_ofNat, hcast]; exact hsub
      exact (O.toCRing.neg_unique (by rw [O.add_comm]; exact O.rNMul_eq_zero_of_pos hpos hnm))
    have hy_eq := O.unit_dot_neg_one_eq_neg d x y hx (hU y hyX) hdot_neg
    rw [← hy_eq]; exact hyX

-- ============================================================================
-- Section 3: Kernel-Checked Scaled Gegenbauer Evaluations (`gegenQ_eval_of_rZMul_eq`)
-- ============================================================================

/-- Evaluate `p : UPoly` at an integer `t : Int` in `Int`. -/
def evalUPolyInt : UPoly → Int → Int
  | [], _ => 0
  | c :: cs, t => c + t * evalUPolyInt cs t

/-- Homogenized scaling `scaleUPoly s deg p` representing `s^deg * p(r)` as a polynomial in `s * r`. -/
def scaleUPoly (s : Int) : Nat → UPoly → UPoly
  | _, [] => []
  | deg, c :: cs => (c * s ^ deg) :: scaleUPoly s (deg - 1) cs

theorem eval_scaleUPoly {R : Type} (C : CRing R) (s : Int) (r : R) :
    ∀ (deg : Nat) (p : UPoly), p.length ≤ deg + 1 →
      UPoly.eval C (scaleUPoly s deg p) (C.rZMul s r) = C.rZMul (s ^ deg) (UPoly.eval C p r)
  | _, [], _ => by simp [scaleUPoly, UPoly.eval, C.rZMul_of_zero]
  | deg, c :: cs, hlen => by
      simp only [scaleUPoly, UPoly.eval]
      cases cs with
      | nil =>
        simp only [scaleUPoly, UPoly.eval, C.mul_zero, C.add_zero]
        unfold CRing.ofInt
        rw [Int.mul_comm c (s ^ deg), C.rZMul_mul_left]
      | cons c' cs' =>
        have hdeg : 1 ≤ deg := by simp only [List.length_cons] at hlen; omega
        have hlen' : (c' :: cs').length ≤ (deg - 1) + 1 := by simp only [List.length_cons] at hlen ⊢; omega
        rw [eval_scaleUPoly C s r (deg - 1) (c' :: cs') hlen']
        rw [C.rZMul_add_right, C.rZMul_mul_rZMul]
        have hpow : s * s ^ (deg - 1) = s ^ deg := by
          have hd : deg = (deg - 1) + 1 := by omega
          conv => rhs; rw [hd]
          rw [Int.pow_succ, Int.mul_comm]
        rw [hpow]
        congr 1
        unfold CRing.ofInt
        rw [Int.mul_comm c (s ^ deg), C.rZMul_mul_left]

theorem evalUPoly_ofInt {R : Type} (C : CRing R) (t : Int) :
    ∀ p : UPoly, UPoly.eval C p (C.ofInt t) = C.ofInt (evalUPolyInt p t)
  | [] => rfl
  | c :: cs => by
      simp only [UPoly.eval, evalUPolyInt]
      rw [evalUPoly_ofInt C t cs, C.ofInt_mul_ofInt, C.ofInt_add]

theorem gegenQPoly_len (d : Nat) : ∀ k : Nat, (gegenQPoly d k).length ≤ k + 1 := by
  have hadd : ∀ p q : UPoly, (UPoly.add p q).length ≤ max p.length q.length := by
    intro p; induction p with
    | nil => intro q; simp [UPoly.add]
    | cons a as ih =>
      intro q; cases q with
      | nil => simp [UPoly.add]
      | cons b bs =>
        simp only [UPoly.add, List.length_cons]
        have := ih bs; omega
  have hscale : ∀ (c : Int) (p : UPoly), (UPoly.scale c p).length = p.length := by
    intro c p; induction p with
    | nil => rfl
    | cons _ _ ih => simp [UPoly.scale, ih]
  intro k
  have h2 : ∀ n, (gegenQPoly d n).length ≤ n + 1 ∧ (gegenQPoly d (n + 1)).length ≤ n + 2 := by
    intro n; induction n with
    | zero => exact ⟨Nat.le_refl 1, Nat.le_refl 2⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      unfold gegenQPoly UPoly.sub
      have h1 := hadd (UPoly.scale (((m + 2) * (d + 2 * m) : Nat) : Int) (0 :: gegenQPoly d (m + 1)))
        (UPoly.scale (-1) (UPoly.scale (((m + 2) * (m + 1) * radCoeff d (m + 1) : Nat) : Int) (gegenQPoly d m)))
      rw [hscale, hscale, hscale, List.length_cons] at h1
      have ha := ih.2
      have hb := ih.1
      omega
  exact (h2 k).1

/-- Kernel-checked exact evaluation of `mult * Q_k^{(d)}(r) = ofInt val` whenever `scale * r = ofInt t`. -/
theorem gegenQ_eval_of_rZMul_eq {R : Type} (O : ORing R) (d k : Nat) (scale mult t val : Int)
    (hs : 0 < scale)
    (hchk : mult * evalUPolyInt (scaleUPoly scale k (gegenQPoly d k)) t = scale ^ k * val)
    (r : R) (hr : O.toCRing.rZMul scale r = O.toCRing.ofInt t) :
    O.toCRing.rZMul mult (gegenQ O.toCRing d k r) = O.toCRing.ofInt val := by
  let C := O.toCRing
  have hsk_pos : 0 < scale ^ k := Int.pow_pos hs
  have hmul_eq : C.rZMul (scale ^ k) (C.rZMul mult (gegenQ C d k r)) = C.rZMul (scale ^ k) (C.ofInt val) := by
    rw [← C.rZMul_mul_left, Int.mul_comm (scale ^ k) mult, C.rZMul_mul_left]
    rw [← eval_gegenQPoly, ← eval_scaleUPoly C scale r k (gegenQPoly d k) (gegenQPoly_len d k),
        hr, evalUPoly_ofInt]
    unfold CRing.ofInt
    rw [← C.rZMul_mul_left, ← C.rZMul_mul_left, hchk]
  have hsub0 : C.rZMul (scale ^ k) (C.sub (C.rZMul mult (gegenQ C d k r)) (C.ofInt val)) = O.zero := by
    unfold CRing.sub
    rw [C.rZMul_add_right, ← C.ofInt_mul (scale ^ k) (C.neg _), C.mul_neg, C.ofInt_mul, hmul_eq, O.add_neg]
  have hnat_pos : 0 < (scale ^ k).toNat := by omega
  have hnm0 : C.rNMul (scale ^ k).toNat (C.sub (C.rZMul mult (gegenQ C d k r)) (C.ofInt val)) = O.zero := by
    have hc : ((scale ^ k).toNat : Int) = scale ^ k := Int.toNat_of_nonneg (by omega)
    rw [← C.rZMul_ofNat, hc]; exact hsub0
  have h0 := O.rNMul_eq_zero_of_pos hnat_pos hnm0
  have hcancel := C.sub_add_cancel (C.rZMul mult (gegenQ C d k r)) (C.ofInt val)
  rw [h0, O.zero_add] at hcancel
  exact hcancel.symm

-- ============================================================================
-- Section 4: Odd-Degree Antipodal Spherical Design Extension (5-, 7-, 11-Design)
-- ============================================================================

/-- Parity of `gegenQ`: even degrees are even, odd degrees are odd. -/
theorem gegenQ_neg_parity {R : Type} (C : CRing R) (d : Nat) (t : R) :
    ∀ k : Nat,
      (gegenQ C d (2 * k) (C.neg t) = gegenQ C d (2 * k) t) ∧
      (gegenQ C d (2 * k + 1) (C.neg t) = C.neg (gegenQ C d (2 * k + 1) t))
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      have ih := gegenQ_neg_parity C d t k
      have heven : gegenQ C d (2 * (k + 1)) (C.neg t) = gegenQ C d (2 * (k + 1)) t := by
        show C.sub (C.rNMul _ (C.mul (C.neg t) (gegenQ C d (2 * k + 1) (C.neg t))))
                   (C.rNMul _ (gegenQ C d (2 * k) (C.neg t))) =
             C.sub (C.rNMul _ (C.mul t (gegenQ C d (2 * k + 1) t)))
                   (C.rNMul _ (gegenQ C d (2 * k) t))
        rw [ih.2, ih.1, C.neg_mul_neg]
      refine ⟨heven, ?_⟩
      show C.sub (C.rNMul _ (C.mul (C.neg t) (gegenQ C d (2 * (k + 1)) (C.neg t))))
                 (C.rNMul _ (gegenQ C d (2 * k + 1) (C.neg t))) =
           C.neg (C.sub (C.rNMul _ (C.mul t (gegenQ C d (2 * (k + 1)) t)))
                        (C.rNMul _ (gegenQ C d (2 * k + 1) t)))
      rw [heven, ih.2, C.neg_mul, ← C.rNMul_neg_distrib, ← C.rNMul_neg_distrib]
      unfold CRing.sub
      rw [C.neg_add_distrib]

/-- Constructive list erasure using `DecidableEq`. -/
private def eraseFirst {α : Type} (dec : DecidableEq α) (a : α) : List α → List α
  | [] => []
  | x :: xs => match dec x a with
    | isTrue _ => xs
    | isFalse _ => x :: eraseFirst dec a xs

private theorem eraseFirst_length {α : Type} (dec : DecidableEq α) (a : α) :
    ∀ L : List α, a ∈ L → (eraseFirst dec a L).length + 1 = L.length
  | [], h => by cases h
  | x :: xs, h => by
      unfold eraseFirst
      cases hdec : dec x a with
      | isTrue _ => rfl
      | isFalse hne =>
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hne
        · simp only [List.length_cons]
          have := eraseFirst_length dec a xs hxs; omega

private theorem eraseFirst_mem_of_ne {α : Type} (dec : DecidableEq α) (a b : α) (hne : b ≠ a) :
    ∀ L : List α, b ∈ L → b ∈ eraseFirst dec a L
  | [], h => by cases h
  | x :: xs, h => by
      unfold eraseFirst
      cases hdec : dec x a with
      | isTrue he =>
        subst he
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
      | isFalse _ =>
        rcases List.mem_cons.mp h with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (eraseFirst_mem_of_ne dec a b hne xs hxs)

private theorem eraseFirst_mem_imp {α : Type} (dec : DecidableEq α) (a b : α) :
    ∀ L : List α, b ∈ eraseFirst dec a L → b ∈ L
  | [], h => by cases h
  | x :: xs, h => by
      unfold eraseFirst at h
      cases hdec : dec x a with
      | isTrue _ => rw [hdec] at h; exact List.mem_cons_of_mem x h
      | isFalse _ =>
        rw [hdec] at h
        rcases List.mem_cons.mp h with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (eraseFirst_mem_imp dec a b xs hxs)

private theorem eraseFirst_pairwise {α : Type} (dec : DecidableEq α) (a : α) :
    ∀ L : List α, L.Pairwise (· ≠ ·) → (eraseFirst dec a L).Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, hP => by
      cases hP with
      | cons hx hxs =>
        unfold eraseFirst
        cases dec x a with
        | isTrue _ => exact hxs
        | isFalse _ =>
          exact List.Pairwise.cons (fun b hb => hx b (eraseFirst_mem_imp dec a b xs hb))
            (eraseFirst_pairwise dec a xs hxs)

private theorem rSumL_eraseFirst {R α : Type} (C : CRing R) (dec : DecidableEq α) (f : α → R) (a : α) :
    ∀ L : List α, a ∈ L → C.rSumL f L = C.add (f a) (C.rSumL f (eraseFirst dec a L))
  | [], h => by cases h
  | x :: xs, h => by
      unfold eraseFirst
      cases hdec : dec x a with
      | isTrue he => subst he; rfl
      | isFalse hne =>
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hne
        · simp only [CRing.rSumL]
          rw [rSumL_eraseFirst C dec f a xs hxs, ← C.add_assoc, C.add_comm (f x) (f a), C.add_assoc]

/-- Constructive permutation invariance of `CRing.rSumL` for duplicate-free lists of equal length. -/
theorem rSumL_eq_of_nodup_subset {R α : Type} (C : CRing R) (dec : DecidableEq α) (f : α → R) :
    ∀ L1 L2 : List α,
      L1.Pairwise (· ≠ ·) → L2.Pairwise (· ≠ ·) →
      L1.length = L2.length → (∀ a ∈ L1, a ∈ L2) →
      C.rSumL f L1 = C.rSumL f L2
  | [], L2, _, _, hlen, _ => by
      cases L2 with
      | nil => rfl
      | cons _ _ => exact absurd hlen (Nat.zero_ne_add_one _)
  | a :: as, L2, hP1, hP2, hlen, hsub => by
      cases hP1 with
      | cons ha has =>
        have ha2 : a ∈ L2 := hsub a List.mem_cons_self
        rw [CRing.rSumL, rSumL_eraseFirst C dec f a L2 ha2]
        congr 1
        have hlen' : as.length = (eraseFirst dec a L2).length := by
          have := eraseFirst_length dec a L2 ha2
          simp only [List.length_cons] at hlen; omega
        exact rSumL_eq_of_nodup_subset C dec f as (eraseFirst dec a L2) has
          (eraseFirst_pairwise dec a L2 hP2) hlen'
          (fun b hb => eraseFirst_mem_of_ne dec a b (Ne.symm (ha b hb)) L2 (hsub b (List.mem_cons_of_mem a hb)))

/-- Decidable equality for `Fin d → R` given `DecidableEq R`. -/
def decEqVec {R : Type} (dec : DecidableEq R) : (d : Nat) → DecidableEq (Fin d → R)
  | 0 => fun _ _ => isTrue (funext (fun i => Fin.elim0 i))
  | d + 1 => fun u v =>
      match dec (u 0) (v 0) with
      | isFalse h0 => isFalse (fun he => h0 (congrFun he 0))
      | isTrue h0 =>
        match decEqVec dec d (fun i => u i.succ) (fun i => v i.succ) with
        | isFalse ht => isFalse (fun he => ht (funext (fun i => congrFun he i.succ)))
        | isTrue ht => isTrue (funext (fun i => Fin.cases h0 (fun j => congrFun ht j) i))

/-- Any antipodal duplicate-free list `X ⊂ R^d` satisfies `∑_{y ∈ X} Q_{2j+1}^{(d)}(⟨x, y⟩) = 0`
    for every `x : Fin d → R` and every `j : Nat`. -/
theorem gegenQ_odd_sum_zero_of_antipodal {R : Type} (O : ORing R) (d : Nat)
    (X : List (Fin d → R)) (hnd : X.Pairwise (· ≠ ·))
    (hant : ∀ y ∈ X, (fun i => O.neg (y i)) ∈ X)
    (x : Fin d → R) (j : Nat) :
    O.toCRing.rSumL (fun y => gegenQ O.toCRing d (2 * j + 1) (O.toCRing.dot d x y)) X = O.zero := by
  let C := O.toCRing
  let negV : (Fin d → R) → (Fin d → R) := fun y i => O.neg (y i)
  have hneg_inj : ∀ a b : Fin d → R, negV a = negV b → a = b := fun a b h => funext (fun i => by
    have hi := congrArg O.neg (congrFun h i)
    rw [C.neg_neg, C.neg_neg] at hi; exact hi)
  have hmap_nd_aux : ∀ L : List (Fin d → R), L.Pairwise (· ≠ ·) → (L.map negV).Pairwise (· ≠ ·) := by
    intro L hL; induction L with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      cases hL with
      | cons ha has =>
        exact List.Pairwise.cons (fun b hb heq => by
          rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
          exact ha c hc (hneg_inj a c heq)) (ih has)
  have hmap_nd : (X.map negV).Pairwise (· ≠ ·) := hmap_nd_aux X hnd
  have hsum_eq : C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) (X.map negV) =
      C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) X :=
    rSumL_eq_of_nodup_subset C (decEqVec O.decEq d) _ (X.map negV) X hmap_nd hnd (List.length_map ..)
      (fun a ha => by rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩; exact hant y hy)
  have hsum_neg : C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) (X.map negV) =
      C.neg (C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) X) := by
    have hmap_sum : ∀ L : List (Fin d → R),
        C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) (L.map negV) =
        C.neg (C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) L) := by
      intro L; induction L with
      | nil => exact C.neg_zero.symm
      | cons y ys ih =>
        simp only [List.map, CRing.rSumL]
        have hdot : C.dot d x (negV y) = C.neg (C.dot d x y) := by
          unfold CRing.dot negV
          rw [← C.fSum_neg]
          exact C.fSum_congr _ _ (fun i => C.mul_neg (x i) (y i))
        rw [hdot, (gegenQ_neg_parity C d (C.dot d x y) j).2, ih, C.neg_add_distrib]
    exact hmap_sum X
  have h2z : C.rNMul 2 (C.rSumL (fun y => gegenQ C d (2 * j + 1) (C.dot d x y)) X) = O.zero := by
    show C.add (C.add O.zero _) _ = O.zero
    rw [O.zero_add]
    conv => lhs; arg 2; rw [← hsum_eq, hsum_neg]
    exact C.neg_add _
  exact O.rNMul_eq_zero_of_pos (by decide) h2z

-- ============================================================================
-- Section 5: Bannai–Sloane Rigidity for `d = 2` (`|X| = 6`, Regular Hexagon)
-- ============================================================================

private theorem polyF2_root_spectrum {R : Type} (O : ORing R) (t : R)
    (h0 : polyF2 O.toCRing t = O.zero) :
    O.toCRing.rZMul 2 t = O.toCRing.ofInt (-2) ∨
    O.toCRing.rZMul 2 t = O.toCRing.ofInt (-1) ∨
    O.toCRing.rZMul 2 t = O.toCRing.ofInt 1 := by
  let C := O.toCRing
  unfold polyF2 at h0
  have h1 := O.rNMul_eq_zero_of_pos (by decide) h0
  rcases O.mul_eq_zero_iff.mp h1 with htp1 | hr1
  · left
    have ht : t = C.neg O.one := (C.neg_unique (by rw [O.add_comm]; exact htp1))
    rw [ht, ← C.ofInt_one, ← C.ofInt_neg]; unfold CRing.ofInt; rw [← C.rZMul_mul_left]; rfl
  · rcases O.mul_eq_zero_iff.mp hr1 with hsq | h2m1
    · right; left
      have h2p1 := O.eq_zero_of_sq_eq_zero hsq
      have heq := C.neg_unique (by rw [O.add_comm]; exact h2p1)
      rw [heq, ← C.ofInt_one, ← C.ofInt_neg]
    · right; right
      have hc := C.sub_add_cancel (C.rZMul 2 t) O.one
      rw [h2m1, O.zero_add] at hc
      rw [← hc, C.ofInt_one]

/-- **Bannai–Sloane Rigidity Theorem for `d = 2` (`|X| = 6`) over Every `ORing R`:**
    Every optimal 6-point kissing configuration on `S¹(R)` satisfies:
    1. Exact sharp inner-product spectrum `2 ⟨x, y⟩ ∈ {-2, -1, 1}` for all distinct `x, y ∈ X`.
    2. Exact spherical 5-design (`∑_{y ∈ X} Q_k^{(2)}(⟨x, y⟩) = 0` for `k = 1, 2, 3, 4, 5`
       at every unit `x ∈ S¹(R)`).
    3. Exact antipodality (`∀ x ∈ X, -x ∈ X`).
    4. Exact pointwise distance distribution `(n_{-2}, n_{-1}, n_1) = (1, 2, 2)` at every `x ∈ X`. -/
theorem bannai_sloane_d2_oring {R : Type} (O : ORing R)
    (X : List (Fin 2 → R)) (hK : IsUnitKissingRing 2 O X) (hLen : X.length = 6) :
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      O.toCRing.rZMul 2 (O.toCRing.dot 2 x y) = O.toCRing.ofInt (-2) ∨
      O.toCRing.rZMul 2 (O.toCRing.dot 2 x y) = O.toCRing.ofInt (-1) ∨
      O.toCRing.rZMul 2 (O.toCRing.dot 2 x y) = O.toCRing.ofInt 1) ∧
    (∀ x ∈ X,
      countScaledDot O 2 2 (-2) x X = 1 ∧
      countScaledDot O 2 2 (-1) x X = 2 ∧
      countScaledDot O 2 2 1 x X = 2) ∧
    (∀ x ∈ X, (fun i => O.neg (x i)) ∈ X) ∧
    (∀ k ∈ [1, 2, 3, 4, 5], ∀ x : Fin 2 → R, O.toCRing.dot 2 x x = O.one →
      O.toCRing.rSumL (fun y => gegenQ O.toCRing 2 k (O.toCRing.dot 2 x y)) X = O.zero) := by
  let C := O.toCRing
  have ⟨hoff, hharm⟩ := delsarte_tight_rigidity_oring O 2 (by decide) 432 6 [864, 360, 36, 1]
    (polyF2 C) (polyF2_gegenQ_expansion C) (polyF2_diag C) (polyF2_nonpos_oring O) X hK hLen
  have hspec : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      C.rZMul 2 (C.dot 2 x y) = C.ofInt (-2) ∨
      C.rZMul 2 (C.dot 2 x y) = C.ofInt (-1) ∨
      C.rZMul 2 (C.dot 2 x y) = C.ofInt 1 :=
    fun x hx y hy hne => polyF2_root_spectrum O _ (hoff x hx y hy hne)
  have htargets_nd : ([-2, -1, 1, 2] : List Int).Pairwise (· ≠ ·) := by decide
  have hdist : ∀ x ∈ X,
      countScaledDot O 2 2 (-2) x X = 1 ∧
      countScaledDot O 2 2 (-1) x X = 2 ∧
      countScaledDot O 2 2 1 x X = 2 := by
    intro x hx
    have hmem : ∀ y ∈ X, ∃ t ∈ ([-2, -1, 1, 2] : List Int), C.rZMul 2 (C.dot 2 x y) = C.ofInt t := by
      intro y hy
      match decEqVec O.decEq 2 x y with
      | isTrue hxy =>
        subst hxy
        exact ⟨2, by decide, by rw [hK.1 x hx]; rfl⟩
      | isFalse hne =>
        rcases hspec x hx y hy hne with h1 | h2 | h3
        · exact ⟨-2, by decide, h1⟩
        · exact ⟨-1, by decide, h2⟩
        · exact ⟨1, by decide, h3⟩
    have hsum := sum_countScaledDot_eq_length O 2 2 [-2, -1, 1, 2] htargets_nd x X hmem
    rw [hLen] at hsum
    have hc2 : countScaledDot O 2 2 2 x X = 1 :=
      countScaledDot_self_eq_one O 2 2 (by decide) X hK x hx
    have hq1_0 := (hharm 0 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq2_0 := (hharm 1 (by decide) (by decide)).2 x (hK.1 x hx)
    let v1 : Int → Int := fun | -2 => -2 | -1 => -1 | 1 => 1 | _ => 2
    let v2 : Int → Int := fun | -2 => 2 | -1 => -1 | 1 => -1 | _ => 2
    have hv1 : ∀ t ∈ ([-2, -1, 1, 2] : List Int), ∀ r : R,
        C.rZMul 2 r = C.ofInt t → C.rZMul 2 (gegenQ C 2 1 r) = C.ofInt (v1 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 2 1 2 2 t (v1 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv2 : ∀ t ∈ ([-2, -1, 1, 2] : List Int), ∀ r : R,
        C.rZMul 2 r = C.ofInt t → C.rZMul 1 (gegenQ C 2 2 r) = C.ofInt (v2 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 2 2 2 1 t (v2 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have he1 := rSumL_eq_ofInt_bucket_sum O 2 2 2 [-2, -1, 1, 2] htargets_nd (gegenQ C 2 1) v1 hv1 x X hmem
    rw [hq1_0, C.rZMul_of_zero] at he1
    have hi1 := O.ofInt_eq_zero_iff.mp he1.symm
    have he2 := rSumL_eq_ofInt_bucket_sum O 2 2 1 [-2, -1, 1, 2] htargets_nd (gegenQ C 2 2) v2 hv2 x X hmem
    rw [hq2_0, C.rZMul_of_zero] at he2
    have hi2 := O.ofInt_eq_zero_iff.mp he2.symm
    simp only [List.map, natListSum, intListSum, v1, v2, hc2] at hsum hi1 hi2
    refine ⟨by omega, by omega, by omega⟩
  have hant : ∀ x ∈ X, (fun i => O.neg (x i)) ∈ X := fun x hx =>
    antipode_mem_of_count_neg_eq_one O 2 2 (by decide) X hK.1 x (hK.1 x hx) (hdist x hx).1
  refine ⟨hspec, hdist, hant, ?_⟩
  intro k hk x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact (hharm 0 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact (hharm 1 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact (hharm 2 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact (hharm 3 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact gegenQ_odd_sum_zero_of_antipodal O 2 X (isUnitKissingRing_nodup 2 O X hK) hant x 2
  cases hk

/-- **Exact Field Characterization of 2D Kissing Attainment:**
    Over every linearly ordered field `F : OField K`, a 6-point unit-sphere kissing
    configuration exists in `K²` if and only if `K` contains a square root of `3`. -/
theorem kissing2_attained_iff_sqrt3_ofield {K : Type} (F : OField K) :
    (∃ X : List (Fin 2 → K), IsUnitKissing 2 F X ∧ X.length = 6) ↔
    (∃ s : K, F.mul s s = F.toCRing.ofInt 3) := by
  constructor
  · rintro ⟨X, hK, hLen⟩
    have hBS := bannai_sloane_d2_oring F.toORing X hK hLen
    cases hX : X with
    | nil => rw [hX] at hLen; cases hLen
    | cons x xs =>
      have hx : x ∈ X := by rw [hX]; exact List.mem_cons_self
      have hcnt1 : countScaledDot F.toORing 2 2 1 x X = 2 := (hBS.2.1 x hx).2.2
      unfold countScaledDot at hcnt1
      cases hf : X.filter (fun y => eqBool F.toORing (F.toCRing.rZMul 2 (F.toCRing.dot 2 x y)) (F.toCRing.ofInt 1)) with
      | nil => rw [hf] at hcnt1; cases hcnt1
      | cons y ys =>
        have hy_mem : y ∈ X.filter (fun z => eqBool F.toORing (F.toCRing.rZMul 2 (F.toCRing.dot 2 x z)) (F.toCRing.ofInt 1)) := by
          rw [hf]; exact List.mem_cons_self
        have ⟨hyX, hyb⟩ := List.mem_filter.mp hy_mem
        have hdot1 : F.toCRing.rZMul 2 (F.toCRing.dot 2 x y) = F.one := by
          have h := (eqBool_eq_true_iff F.toORing _ _).mp hyb
          rw [F.toCRing.ofInt_one] at h; exact h
        let C := F.toCRing
        let s := C.rZMul 2 (C.sub (F.mul (x 0) (y 1)) (F.mul (x 1) (y 0)))
        refine ⟨s, ?_⟩
        have hlag : F.mul (C.sub (F.mul (x 0) (y 1)) (F.mul (x 1) (y 0)))
                          (C.sub (F.mul (x 0) (y 1)) (F.mul (x 1) (y 0))) =
            C.sub (F.mul (C.dot 2 x x) (C.dot 2 y y)) (F.mul (C.dot 2 x y) (C.dot 2 x y)) := by
          have hdx : C.dot 2 x x = F.add (F.mul (x 0) (x 0)) (F.mul (x 1) (x 1)) := by
            change F.add (F.mul (x 0) (x 0)) (F.add (F.mul (x 1) (x 1)) F.zero) = _; rw [C.add_zero]
          have hdy : C.dot 2 y y = F.add (F.mul (y 0) (y 0)) (F.mul (y 1) (y 1)) := by
            change F.add (F.mul (y 0) (y 0)) (F.add (F.mul (y 1) (y 1)) F.zero) = _; rw [C.add_zero]
          have hdxy : C.dot 2 x y = F.add (F.mul (x 0) (y 0)) (F.mul (x 1) (y 1)) := by
            change F.add (F.mul (x 0) (y 0)) (F.add (F.mul (x 1) (y 1)) F.zero) = _; rw [C.add_zero]
          rw [hdx, hdy, hdxy]
          let env : Nat → K := fun | 0 => x 0 | 1 => x 1 | 2 => y 0 | _ => y 1
          have heq :
              pMul (pSub (pMul (pVar 0) (pVar 3)) (pMul (pVar 1) (pVar 2)))
                   (pSub (pMul (pVar 0) (pVar 3)) (pMul (pVar 1) (pVar 2))) =
              pSub (pMul (pMerge (pMul (pVar 0) (pVar 0)) (pMul (pVar 1) (pVar 1)))
                         (pMerge (pMul (pVar 2) (pVar 2)) (pMul (pVar 3) (pVar 3))))
                   (pMul (pMerge (pMul (pVar 0) (pVar 2)) (pMul (pVar 1) (pVar 3)))
                         (pMerge (pMul (pVar 0) (pVar 2)) (pMul (pVar 1) (pVar 3)))) := rfl
          have h := cring_norm_eq C env _ _ heq
          simp only [evalNorm_pMul, evalNorm_pSub, evalNorm_pMerge, evalNorm_pVar] at h
          exact h
        dsimp only [s]
        rw [C.rZMul_mul_rZMul, hlag, hK.1 x hx, hK.1 y hyX, F.one_mul]
        have hsub : C.rZMul (2 * 2) (C.sub F.one (F.mul (C.dot 2 x y) (C.dot 2 x y))) =
            C.sub (C.ofInt 4) (F.mul (C.rZMul 2 (C.dot 2 x y)) (C.rZMul 2 (C.dot 2 x y))) := by
          unfold CRing.sub
          rw [C.rZMul_add_right, ← C.ofInt_mul (2 * 2) (F.neg _), C.mul_neg, C.ofInt_mul, C.rZMul_mul_rZMul]
          rfl
        rw [hsub, hdot1, F.one_mul]
        unfold CRing.sub
        rw [← C.ofInt_one, ← C.ofInt_neg, ← C.ofInt_add]
        rfl
  · rintro ⟨s, hs3⟩
    exact hex2_attained_of_sqrt3_ofield F s hs3

-- ============================================================================
-- Section 6: Bannai–Sloane Rigidity for `E₈` (`d = 8, |X| = 240`) over Every `ORing R`
-- ============================================================================

private theorem polyF8_root_spectrum {R : Type} (O : ORing R) (t : R)
    (h0 : polyF8 O.toCRing t = O.zero) :
    O.toCRing.rZMul 2 t = O.toCRing.ofInt (-2) ∨
    O.toCRing.rZMul 2 t = O.toCRing.ofInt (-1) ∨
    O.toCRing.rZMul 2 t = O.toCRing.ofInt 0 ∨
    O.toCRing.rZMul 2 t = O.toCRing.ofInt 1 := by
  let C := O.toCRing
  unfold polyF8 at h0
  have h1 := O.rNMul_eq_zero_of_pos (by decide) h0
  rcases O.mul_eq_zero_iff.mp h1 with htp1 | hr1
  · left
    have ht : t = C.neg O.one := C.neg_unique (by rw [O.add_comm]; exact htp1)
    rw [ht, ← C.ofInt_one, ← C.ofInt_neg]; unfold CRing.ofInt; rw [← C.rZMul_mul_left]; rfl
  · rcases O.mul_eq_zero_iff.mp hr1 with hsq1 | hr2
    · right; left
      have h2p1 := O.eq_zero_of_sq_eq_zero hsq1
      have heq := C.neg_unique (by rw [O.add_comm]; exact h2p1)
      rw [heq, ← C.ofInt_one, ← C.ofInt_neg]
    · rcases O.mul_eq_zero_iff.mp hr2 with hsq2 | h2m1
      · right; right; left
        have ht0 := O.eq_zero_of_sq_eq_zero hsq2
        rw [ht0, C.rZMul_of_zero]; rfl
      · right; right; right
        have hc := C.sub_add_cancel (C.rZMul 2 t) O.one
        rw [h2m1, O.zero_add] at hc
        rw [← hc, C.ofInt_one]

/-- **Bannai–Sloane Rigidity Theorem for `E₈` (`d = 8, |X| = 240`) over Every `ORing R`:**
    Every optimal 240-point kissing configuration on `S⁷(R)` satisfies:
    1. Exact sharp inner-product spectrum: `2 ⟨x, y⟩ ∈ {-2, -1, 0, 1}` for all distinct `x, y ∈ X`.
    2. Exact pointwise distance distribution at EVERY `x ∈ X`:
       `(n_{-2}, n_{-1}, n_0, n_1) = (1, 56, 126, 56)`.
    3. Exact antipodality: `∀ x ∈ X, -x ∈ X`.
    4. Exact spherical 7-design: `∑_{y ∈ X} Q_k^{(8)}(⟨x, y⟩) = 0` for `k = 1, …, 7`
       at every unit `x ∈ S⁷(R)` (and `∑_{y ∈ X} H_k(y) = 0` for `k = 1, …, 6`). -/
theorem bannai_sloane_e8_oring {R : Type} (O : ORing R)
    (X : List (Fin 8 → R)) (hK : IsUnitKissingRing 8 O X) (hLen : X.length = 240) :
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      O.toCRing.rZMul 2 (O.toCRing.dot 8 x y) = O.toCRing.ofInt (-2) ∨
      O.toCRing.rZMul 2 (O.toCRing.dot 8 x y) = O.toCRing.ofInt (-1) ∨
      O.toCRing.rZMul 2 (O.toCRing.dot 8 x y) = O.toCRing.ofInt 0 ∨
      O.toCRing.rZMul 2 (O.toCRing.dot 8 x y) = O.toCRing.ofInt 1) ∧
    (∀ x ∈ X,
      countScaledDot O 8 2 (-2) x X = 1 ∧
      countScaledDot O 8 2 (-1) x X = 56 ∧
      countScaledDot O 8 2 0 x X = 126 ∧
      countScaledDot O 8 2 1 x X = 56) ∧
    (∀ x ∈ X, (fun i => O.neg (x i)) ∈ X) ∧
    (∀ k ∈ [1, 2, 3, 4, 5, 6, 7], ∀ x : Fin 8 → R, O.toCRing.dot 8 x x = O.one →
      O.toCRing.rSumL (fun y => gegenQ O.toCRing 8 k (O.toCRing.dot 8 x y)) X = O.zero) := by
  let C := O.toCRing
  have ⟨hoff, hharm⟩ := delsarte_tight_rigidity_oring O 8 (by decide) 1451520 240
    [11612160, 2592000, 224640, 7980, 144, 1]
    (polyF8 C) (polyF8_gegenQ_expansion C) (polyF8_diag C) (polyF8_nonpos_oring O) X hK hLen
  have hspec : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      C.rZMul 2 (C.dot 8 x y) = C.ofInt (-2) ∨
      C.rZMul 2 (C.dot 8 x y) = C.ofInt (-1) ∨
      C.rZMul 2 (C.dot 8 x y) = C.ofInt 0 ∨
      C.rZMul 2 (C.dot 8 x y) = C.ofInt 1 :=
    fun x hx y hy hne => polyF8_root_spectrum O _ (hoff x hx y hy hne)
  have htargets_nd : ([-2, -1, 0, 1, 2] : List Int).Pairwise (· ≠ ·) := by decide
  have hdist : ∀ x ∈ X,
      countScaledDot O 8 2 (-2) x X = 1 ∧
      countScaledDot O 8 2 (-1) x X = 56 ∧
      countScaledDot O 8 2 0 x X = 126 ∧
      countScaledDot O 8 2 1 x X = 56 := by
    intro x hx
    have hmem : ∀ y ∈ X, ∃ t ∈ ([-2, -1, 0, 1, 2] : List Int), C.rZMul 2 (C.dot 8 x y) = C.ofInt t := by
      intro y hy
      match decEqVec O.decEq 8 x y with
      | isTrue hxy =>
        subst hxy
        exact ⟨2, by decide, by rw [hK.1 x hx]; rfl⟩
      | isFalse hne =>
        rcases hspec x hx y hy hne with h1 | h2 | h3 | h4
        · exact ⟨-2, by decide, h1⟩
        · exact ⟨-1, by decide, h2⟩
        · exact ⟨0, by decide, h3⟩
        · exact ⟨1, by decide, h4⟩
    have hsum := sum_countScaledDot_eq_length O 8 2 [-2, -1, 0, 1, 2] htargets_nd x X hmem
    rw [hLen] at hsum
    have hc2 : countScaledDot O 8 2 2 x X = 1 :=
      countScaledDot_self_eq_one O 8 2 (by decide) X hK x hx
    have hq1_0 := (hharm 0 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq2_0 := (hharm 1 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq3_0 := (hharm 2 (by decide) (by decide)).2 x (hK.1 x hx)
    let v1 : Int → Int := fun | -2 => -2 | -1 => -1 | 0 => 0 | 1 => 1 | _ => 2
    let v2 : Int → Int := fun | -2 => 14 | -1 => 2 | 0 => -2 | 1 => 2 | _ => 14
    let v3 : Int → Int := fun | -2 => -336 | -1 => 12 | 0 => 0 | 1 => -12 | _ => 336
    have hv1 : ∀ t ∈ ([-2, -1, 0, 1, 2] : List Int), ∀ r : R,
        C.rZMul 2 r = C.ofInt t → C.rZMul 2 (gegenQ C 8 1 r) = C.ofInt (v1 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 8 1 2 2 t (v1 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv2 : ∀ t ∈ ([-2, -1, 0, 1, 2] : List Int), ∀ r : R,
        C.rZMul 2 r = C.ofInt t → C.rZMul 1 (gegenQ C 8 2 r) = C.ofInt (v2 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 8 2 2 1 t (v2 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv3 : ∀ t ∈ ([-2, -1, 0, 1, 2] : List Int), ∀ r : R,
        C.rZMul 2 r = C.ofInt t → C.rZMul 1 (gegenQ C 8 3 r) = C.ofInt (v3 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 8 3 2 1 t (v3 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have he1 := rSumL_eq_ofInt_bucket_sum O 8 2 2 [-2, -1, 0, 1, 2] htargets_nd (gegenQ C 8 1) v1 hv1 x X hmem
    rw [hq1_0, C.rZMul_of_zero] at he1
    have hi1 := O.ofInt_eq_zero_iff.mp he1.symm
    have he2 := rSumL_eq_ofInt_bucket_sum O 8 2 1 [-2, -1, 0, 1, 2] htargets_nd (gegenQ C 8 2) v2 hv2 x X hmem
    rw [hq2_0, C.rZMul_of_zero] at he2
    have hi2 := O.ofInt_eq_zero_iff.mp he2.symm
    have he3 := rSumL_eq_ofInt_bucket_sum O 8 2 1 [-2, -1, 0, 1, 2] htargets_nd (gegenQ C 8 3) v3 hv3 x X hmem
    rw [hq3_0, C.rZMul_of_zero] at he3
    have hi3 := O.ofInt_eq_zero_iff.mp he3.symm
    simp only [List.map, natListSum, intListSum, v1, v2, v3, hc2] at hsum hi1 hi2 hi3
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hant : ∀ x ∈ X, (fun i => O.neg (x i)) ∈ X := fun x hx =>
    antipode_mem_of_count_neg_eq_one O 8 2 (by decide) X hK.1 x (hK.1 x hx) (hdist x hx).1
  refine ⟨hspec, hdist, hant, ?_⟩
  intro k hk x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 0 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 1 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 2 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 3 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 4 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 5 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact gegenQ_odd_sum_zero_of_antipodal O 8 X (isUnitKissingRing_nodup 8 O X hK) hant x 3
  cases hk

-- ============================================================================
-- Section 7: Bannai–Sloane Rigidity for Leech `Λ₂₄` (`d = 24, |X| = 196,560`)
-- ============================================================================

private theorem polyF24_root_spectrum {R : Type} (O : ORing R) (t : R)
    (h0 : polyF24 O.toCRing t = O.zero) :
    O.toCRing.rZMul 4 t = O.toCRing.ofInt (-4) ∨
    O.toCRing.rZMul 4 t = O.toCRing.ofInt (-2) ∨
    O.toCRing.rZMul 4 t = O.toCRing.ofInt (-1) ∨
    O.toCRing.rZMul 4 t = O.toCRing.ofInt 0 ∨
    O.toCRing.rZMul 4 t = O.toCRing.ofInt 1 ∨
    O.toCRing.rZMul 4 t = O.toCRing.ofInt 2 := by
  let C := O.toCRing
  unfold polyF24 at h0
  have h1 := O.rNMul_eq_zero_of_pos (by decide) h0
  rcases O.mul_eq_zero_iff.mp h1 with htp1 | hr1
  · left
    have ht : t = C.neg O.one := C.neg_unique (by rw [O.add_comm]; exact htp1)
    rw [ht, ← C.ofInt_one, ← C.ofInt_neg]; unfold CRing.ofInt; rw [← C.rZMul_mul_left]; rfl
  · rcases O.mul_eq_zero_iff.mp hr1 with hsq1 | hr2
    · right; left
      have h2p1 := O.eq_zero_of_sq_eq_zero hsq1
      have h2t : C.rZMul 2 t = C.neg O.one := C.neg_unique (by rw [O.add_comm]; exact h2p1)
      have h4t : C.rZMul 4 t = C.rZMul 2 (C.rZMul 2 t) := by rw [← C.rZMul_mul_left]; rfl
      rw [h4t, h2t, ← C.ofInt_one, ← C.ofInt_neg]; unfold CRing.ofInt; rw [← C.rZMul_mul_left]; rfl
    · rcases O.mul_eq_zero_iff.mp hr2 with hsq2 | hr3
      · right; right; left
        have h4p1 := O.eq_zero_of_sq_eq_zero hsq2
        have heq := C.neg_unique (by rw [O.add_comm]; exact h4p1)
        rw [heq, ← C.ofInt_one, ← C.ofInt_neg]
      · rcases O.mul_eq_zero_iff.mp hr3 with hsq3 | hr4
        · right; right; right; left
          have ht0 := O.eq_zero_of_sq_eq_zero hsq3
          rw [ht0, C.rZMul_of_zero]; rfl
        · rcases O.mul_eq_zero_iff.mp hr4 with hsq4 | h2m1
          · right; right; right; right; left
            have h4m1 := O.eq_zero_of_sq_eq_zero hsq4
            have hc := C.sub_add_cancel (C.rZMul 4 t) O.one
            rw [h4m1, O.zero_add] at hc
            rw [← hc, C.ofInt_one]
          · right; right; right; right; right
            have hc := C.sub_add_cancel (C.rZMul 2 t) O.one
            rw [h2m1, O.zero_add] at hc
            have h4t : C.rZMul 4 t = C.rZMul 2 (C.rZMul 2 t) := by rw [← C.rZMul_mul_left]; rfl
            rw [h4t, ← hc]; rfl

/-- **Bannai–Sloane Rigidity Theorem for Leech `Λ₂₄` (`d = 24, |X| = 196,560`) over Every `ORing R`:**
    Every optimal 196,560-point kissing configuration on `S²³(R)` satisfies:
    1. Exact sharp inner-product spectrum: `4 ⟨x, y⟩ ∈ {-4, -2, -1, 0, 1, 2}` for all distinct `x, y ∈ X`.
    2. Exact pointwise distance distribution at EVERY `x ∈ X`:
       `(n_{-4}, n_{-2}, n_{-1}, n_0, n_1, n_2) = (1, 4600, 47104, 93150, 47104, 4600)`.
    3. Exact antipodality: `∀ x ∈ X, -x ∈ X`.
    4. Exact spherical 11-design: `∑_{y ∈ X} Q_k^{(24)}(⟨x, y⟩) = 0` for `k = 1, …, 11`
       at every unit `x ∈ S²³(R)` (and `∑_{y ∈ X} H_k(y) = 0` for `k = 1, …, 10`). -/
theorem bannai_sloane_leech24_oring {R : Type} (O : ORing R)
    (X : List (Fin 24 → R)) (hK : IsUnitKissingRing 24 O X) (hLen : X.length = 196560) :
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt (-4) ∨
      O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt (-2) ∨
      O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt (-1) ∨
      O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt 0 ∨
      O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt 1 ∨
      O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt 2) ∧
    (∀ x ∈ X,
      countScaledDot O 24 4 (-4) x X = 1 ∧
      countScaledDot O 24 4 (-2) x X = 4600 ∧
      countScaledDot O 24 4 (-1) x X = 47104 ∧
      countScaledDot O 24 4 0 x X = 93150 ∧
      countScaledDot O 24 4 1 x X = 47104 ∧
      countScaledDot O 24 4 2 x X = 4600) ∧
    (∀ x ∈ X, (fun i => O.neg (x i)) ∈ X) ∧
    (∀ k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], ∀ x : Fin 24 → R, O.toCRing.dot 24 x x = O.one →
      O.toCRing.rSumL (fun y => gegenQ O.toCRing 24 k (O.toCRing.dot 24 x y)) X = O.zero) := by
  let C := O.toCRing
  have ⟨hoff, hharm⟩ := delsarte_tight_rigidity_oring O 24 (by decide) 1139283532800000 196560
    [27342804787200000, 4791692505600000, 377899603200000,
     13432422780000, 303436627200, 3801407400, 33825600, 171000, 600, 1]
    (polyF24 C) (polyF24_gegenQ_expansion C) (polyF24_diag C) (polyF24_nonpos_oring O) X hK hLen
  have hspec : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      C.rZMul 4 (C.dot 24 x y) = C.ofInt (-4) ∨
      C.rZMul 4 (C.dot 24 x y) = C.ofInt (-2) ∨
      C.rZMul 4 (C.dot 24 x y) = C.ofInt (-1) ∨
      C.rZMul 4 (C.dot 24 x y) = C.ofInt 0 ∨
      C.rZMul 4 (C.dot 24 x y) = C.ofInt 1 ∨
      C.rZMul 4 (C.dot 24 x y) = C.ofInt 2 :=
    fun x hx y hy hne => polyF24_root_spectrum O _ (hoff x hx y hy hne)
  have htargets_nd : ([-4, -2, -1, 0, 1, 2, 4] : List Int).Pairwise (· ≠ ·) := by decide
  have hdist : ∀ x ∈ X,
      countScaledDot O 24 4 (-4) x X = 1 ∧
      countScaledDot O 24 4 (-2) x X = 4600 ∧
      countScaledDot O 24 4 (-1) x X = 47104 ∧
      countScaledDot O 24 4 0 x X = 93150 ∧
      countScaledDot O 24 4 1 x X = 47104 ∧
      countScaledDot O 24 4 2 x X = 4600 := by
    intro x hx
    have hmem : ∀ y ∈ X, ∃ t ∈ ([-4, -2, -1, 0, 1, 2, 4] : List Int), C.rZMul 4 (C.dot 24 x y) = C.ofInt t := by
      intro y hy
      match decEqVec O.decEq 24 x y with
      | isTrue hxy =>
        subst hxy
        exact ⟨4, by decide, by rw [hK.1 x hx]; rfl⟩
      | isFalse hne =>
        rcases hspec x hx y hy hne with h1 | h2 | h3 | h4 | h5 | h6
        · exact ⟨-4, by decide, h1⟩
        · exact ⟨-2, by decide, h2⟩
        · exact ⟨-1, by decide, h3⟩
        · exact ⟨0, by decide, h4⟩
        · exact ⟨1, by decide, h5⟩
        · exact ⟨2, by decide, h6⟩
    have hsum := sum_countScaledDot_eq_length O 24 4 [-4, -2, -1, 0, 1, 2, 4] htargets_nd x X hmem
    rw [hLen] at hsum
    have hc4 : countScaledDot O 24 4 4 x X = 1 :=
      countScaledDot_self_eq_one O 24 4 (by decide) X hK x hx
    have hq1_0 := (hharm 0 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq2_0 := (hharm 1 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq3_0 := (hharm 2 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq4_0 := (hharm 3 (by decide) (by decide)).2 x (hK.1 x hx)
    have hq5_0 := (hharm 4 (by decide) (by decide)).2 x (hK.1 x hx)
    let v1 : Int → Int := fun | -4 => -4 | -2 => -2 | -1 => -1 | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4
    let v2 : Int → Int := fun | -4 => 46 | -2 => 10 | -1 => 1 | 0 => -2 | 1 => 1 | 2 => 10 | _ => 46
    let v3 : Int → Int := fun | -4 => -6624 | -2 => -504 | -1 => 99 | 0 => 0 | 1 => -99 | 2 => 504 | _ => 6624
    let v4 : Int → Int := fun | -4 => 331200 | -2 => 5472 | -1 => -2250 | 0 => 1728 | 1 => -2250 | 2 => 5472 | _ => 331200
    let v5 : Int → Int := fun | -4 => -43056000 | -2 => 93600 | -1 => -14625 | 0 => 0 | 1 => 14625 | 2 => -93600 | _ => 43056000
    have hv1 : ∀ t ∈ ([-4, -2, -1, 0, 1, 2, 4] : List Int), ∀ r : R,
        C.rZMul 4 r = C.ofInt t → C.rZMul 4 (gegenQ C 24 1 r) = C.ofInt (v1 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 24 1 4 4 t (v1 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv2 : ∀ t ∈ ([-4, -2, -1, 0, 1, 2, 4] : List Int), ∀ r : R,
        C.rZMul 4 r = C.ofInt t → C.rZMul 1 (gegenQ C 24 2 r) = C.ofInt (v2 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 24 2 4 1 t (v2 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv3 : ∀ t ∈ ([-4, -2, -1, 0, 1, 2, 4] : List Int), ∀ r : R,
        C.rZMul 4 r = C.ofInt t → C.rZMul 2 (gegenQ C 24 3 r) = C.ofInt (v3 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 24 3 4 2 t (v3 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv4 : ∀ t ∈ ([-4, -2, -1, 0, 1, 2, 4] : List Int), ∀ r : R,
        C.rZMul 4 r = C.ofInt t → C.rZMul 1 (gegenQ C 24 4 r) = C.ofInt (v4 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 24 4 4 1 t (v4 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have hv5 : ∀ t ∈ ([-4, -2, -1, 0, 1, 2, 4] : List Int), ∀ r : R,
        C.rZMul 4 r = C.ofInt t → C.rZMul 1 (gegenQ C 24 5 r) = C.ofInt (v5 t) := by
      intro t ht r hr
      apply gegenQ_eval_of_rZMul_eq O 24 5 4 1 t (v5 t) (by decide) _ r hr
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      rcases List.mem_cons.mp ht with rfl | ht; · decide +kernel
      cases ht
    have he1 := rSumL_eq_ofInt_bucket_sum O 24 4 4 [-4, -2, -1, 0, 1, 2, 4] htargets_nd (gegenQ C 24 1) v1 hv1 x X hmem
    rw [hq1_0, C.rZMul_of_zero] at he1; have hi1 := O.ofInt_eq_zero_iff.mp he1.symm
    have he2 := rSumL_eq_ofInt_bucket_sum O 24 4 1 [-4, -2, -1, 0, 1, 2, 4] htargets_nd (gegenQ C 24 2) v2 hv2 x X hmem
    rw [hq2_0, C.rZMul_of_zero] at he2; have hi2 := O.ofInt_eq_zero_iff.mp he2.symm
    have he3 := rSumL_eq_ofInt_bucket_sum O 24 4 2 [-4, -2, -1, 0, 1, 2, 4] htargets_nd (gegenQ C 24 3) v3 hv3 x X hmem
    rw [hq3_0, C.rZMul_of_zero] at he3; have hi3 := O.ofInt_eq_zero_iff.mp he3.symm
    have he4 := rSumL_eq_ofInt_bucket_sum O 24 4 1 [-4, -2, -1, 0, 1, 2, 4] htargets_nd (gegenQ C 24 4) v4 hv4 x X hmem
    rw [hq4_0, C.rZMul_of_zero] at he4; have hi4 := O.ofInt_eq_zero_iff.mp he4.symm
    have he5 := rSumL_eq_ofInt_bucket_sum O 24 4 1 [-4, -2, -1, 0, 1, 2, 4] htargets_nd (gegenQ C 24 5) v5 hv5 x X hmem
    rw [hq5_0, C.rZMul_of_zero] at he5; have hi5 := O.ofInt_eq_zero_iff.mp he5.symm
    simp only [List.map, natListSum, intListSum, v1, v2, v3, v4, v5, hc4] at hsum hi1 hi2 hi3 hi4 hi5
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hant : ∀ x ∈ X, (fun i => O.neg (x i)) ∈ X := fun x hx =>
    antipode_mem_of_count_neg_eq_one O 24 4 (by decide) X hK.1 x (hK.1 x hx) (hdist x hx).1
  refine ⟨hspec, hdist, hant, ?_⟩
  intro k hk x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 0 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 1 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 2 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 3 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 4 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 5 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 6 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 7 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 8 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk; · exact (hharm 9 (by decide) (by decide)).2 x hx
  rcases List.mem_cons.mp hk with rfl | hk
  · exact gegenQ_odd_sum_zero_of_antipodal O 24 X (isUnitKissingRing_nodup 24 O X hK) hant x 5
  cases hk

-- ============================================================================
-- Section 8: Integral Even-Lattice Generation Corollaries (`ℤX`)
-- ============================================================================

/-- Finite `ℤ`-linear combination `∑ (a_j • v_j)` in `R^d`. -/
def zComb {R : Type} (C : CRing R) (d : Nat) : List (Int × (Fin d → R)) → (Fin d → R)
  | [] => fun _ => C.zero
  | (a, v) :: rest => fun i => C.add (C.rZMul a (v i)) (zComb C d rest i)

/-- General integrality and evenness of `ℤ`-linear combinations when `scale * ⟨x, y⟩ ∈ ℤ`
    and `⟨x, x⟩ = 1` for all generators `x, y ∈ X`. -/
theorem zComb_integral_and_even {R : Type} (O : ORing R) (d : Nat) (scale halfScale : Int)
    (hsh : scale = 2 * halfScale) (hhpos : 0 < halfScale)
    (X : List (Fin d → R))
    (hUnit : ∀ x ∈ X, O.toCRing.dot d x x = O.one)
    (hInt : ∀ x ∈ X, ∀ y ∈ X, ∃ z : Int, O.toCRing.rZMul scale (O.toCRing.dot d x y) = O.toCRing.ofInt z) :
    (∀ L1 L2 : List (Int × (Fin d → R)),
      (∀ p ∈ L1, p.2 ∈ X) → (∀ p ∈ L2, p.2 ∈ X) →
      ∃ z : Int, O.toCRing.rZMul scale (O.toCRing.dot d (zComb O.toCRing d L1) (zComb O.toCRing d L2)) =
        O.toCRing.ofInt z) ∧
    (∀ L : List (Int × (Fin d → R)), (∀ p ∈ L, p.2 ∈ X) →
      (∃ k : Int, O.toCRing.rZMul halfScale (O.toCRing.dot d (zComb O.toCRing d L) (zComb O.toCRing d L)) =
        O.toCRing.ofInt k ∧ 0 ≤ k) ∧
      ((∃ i : Fin d, zComb O.toCRing d L i ≠ O.zero) →
        O.le O.one (O.toCRing.rZMul halfScale (O.toCRing.dot d (zComb O.toCRing d L) (zComb O.toCRing d L))))) := by
  let C := O.toCRing
  have hbil : ∀ (L1 L2 : List (Int × (Fin d → R))),
      (∀ p ∈ L1, p.2 ∈ X) → (∀ p ∈ L2, p.2 ∈ X) →
      ∃ z : Int, C.rZMul scale (C.dot d (zComb C d L1) (zComb C d L2)) = C.ofInt z := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 _ _
      exact ⟨0, by rw [zComb, C.dot_zero_left, C.rZMul_of_zero]; rfl⟩
    | cons p rest ih1 =>
      intro L2 hL1 hL2
      rcases p with ⟨a, v⟩
      have hv : v ∈ X := hL1 (a, v) List.mem_cons_self
      have ⟨zrest, hzrest⟩ := ih1 L2 (fun q hq => hL1 q (List.mem_cons_of_mem _ hq)) hL2
      have hsingle : ∀ (M : List (Int × (Fin d → R))), (∀ q ∈ M, q.2 ∈ X) →
          ∃ z : Int, C.rZMul scale (C.dot d v (zComb C d M)) = C.ofInt z := by
        intro M; induction M with
        | nil => intro _; exact ⟨0, by rw [zComb, C.dot_zero_right, C.rZMul_of_zero]; rfl⟩
        | cons q qs ihm =>
          intro hM
          rcases q with ⟨b, w⟩
          have ⟨z1, hz1⟩ := hInt v hv w (hM (b, w) List.mem_cons_self)
          have ⟨z2, hz2⟩ := ihm (fun r hr => hM r (List.mem_cons_of_mem _ hr))
          refine ⟨b * z1 + z2, ?_⟩
          rw [zComb, C.dot_add_right, C.rZMul_add_right, C.dot_rZMul_right,
              ← C.rZMul_mul_left, Int.mul_comm scale b, C.rZMul_mul_left, hz1, hz2,
              C.ofInt_add]
          congr 1
          unfold CRing.ofInt; rw [← C.rZMul_mul_left]
      have ⟨z1, hz1⟩ := hsingle L2 hL2
      refine ⟨a * z1 + zrest, ?_⟩
      rw [zComb, C.dot_add_left, C.rZMul_add_right, C.dot_rZMul_left,
          ← C.rZMul_mul_left, Int.mul_comm scale a, C.rZMul_mul_left, hz1, hzrest, C.ofInt_add]
      congr 1
      unfold CRing.ofInt; rw [← C.rZMul_mul_left]
  refine ⟨hbil, ?_⟩
  intro L hL
  have heven : ∃ k : Int, C.rZMul halfScale (C.dot d (zComb C d L) (zComb C d L)) = C.ofInt k := by
    induction L with
    | nil => exact ⟨0, by rw [zComb, C.dot_zero_left, C.rZMul_of_zero]; rfl⟩
    | cons p rest ih =>
      rcases p with ⟨a, v⟩
      have hv : v ∈ X := hL (a, v) List.mem_cons_self
      have hrest := fun q hq => hL q (List.mem_cons_of_mem (a, v) hq)
      have ⟨krest, hkrest⟩ := ih hrest
      have ⟨zcross, hzcross⟩ := hbil [(a, v)] rest
        (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact hv; cases hq') hrest
      have hcross_eq : C.dot d (fun i => C.rZMul a (v i)) (zComb C d rest) =
          C.dot d (zComb C d [(a, v)]) (zComb C d rest) := by
        have h1 : zComb C d [(a, v)] = fun i => C.rZMul a (v i) := by
          funext i; simp only [zComb, C.add_zero]
        rw [h1]
      refine ⟨halfScale * (a * a) + zcross + krest, ?_⟩
      rw [zComb, C.dot_add_left, C.dot_add_right, C.dot_add_right,
          C.dot_comm d (zComb C d rest) (fun i => C.rZMul a (v i)),
          C.rZMul_add_right, C.rZMul_add_right, C.rZMul_add_right, hkrest]
      have hdiag : C.rZMul halfScale (C.dot d (fun i => C.rZMul a (v i)) (fun i => C.rZMul a (v i))) =
          C.ofInt (halfScale * (a * a)) := by
        rw [C.dot_rZMul_left, C.dot_rZMul_right, hUnit v hv, ← C.rZMul_mul_left, ← C.rZMul_mul_left,
            Int.mul_assoc]
        rfl
      have h2cross : O.add (C.rZMul halfScale (C.dot d (fun i => C.rZMul a (v i)) (zComb C d rest)))
                           (C.rZMul halfScale (C.dot d (fun i => C.rZMul a (v i)) (zComb C d rest))) =
          C.ofInt zcross := by
        rw [hcross_eq, ← C.rZMul_add]
        have hh2 : halfScale + halfScale = scale := by omega
        rw [hh2]; exact hzcross
      rw [hdiag, C.add_assoc, ← C.add_assoc (C.rZMul halfScale (C.dot d _ (zComb C d rest))),
          h2cross, ← C.add_assoc, C.ofInt_add, C.ofInt_add]
  rcases heven with ⟨k, hk⟩
  have hnn_dot : O.le O.zero (C.dot d (zComb C d L) (zComb C d L)) :=
    O.fSum_nonneg _ (fun i => O.sq_nonneg _)
  have hnn_k : 0 ≤ k := by
    have hle : O.le (C.ofInt 0) (C.ofInt k) := by
      rw [← hk, C.ofInt_zero, ← C.ofInt_mul]
      exact O.mul_nonneg _ _ (O.ofInt_nonneg halfScale (by omega)) hnn_dot
    exact O.ofInt_le_iff.mp hle
  refine ⟨⟨k, hk, hnn_k⟩, ?_⟩
  rintro ⟨i0, hi0⟩
  have hpos_k : 0 < k := by
    by_cases hk0 : k = 0
    · exfalso
      rw [hk0, C.ofInt_zero] at hk
      have hpos_nat : 0 < halfScale.toNat := by omega
      have hcast : (halfScale.toNat : Int) = halfScale := Int.toNat_of_nonneg (by omega)
      have hnm : C.rNMul halfScale.toNat (C.dot d (zComb C d L) (zComb C d L)) = O.zero := by
        rw [← C.rZMul_ofNat, hcast]; exact hk
      have hdot0 := O.rNMul_eq_zero_of_pos hpos_nat hnm
      have hall0 := O.fSum_eq_zero_of_nonneg _ (fun i => O.sq_nonneg _) hdot0
      exact hi0 (O.eq_zero_of_sq_eq_zero (hall0 i0))
    · omega
  rw [hk, ← C.ofInt_one]
  exact O.ofInt_le_ofInt (by omega)

/-- **Integral Even-Lattice Corollary for `E₈` (`d = 8, |X| = 240`) over Every `ORing R`:**
    For any optimal 240-point kissing configuration `X ⊂ S⁷(R)`, its `ℤ`-span satisfies:
    1. `2 ⟨u, v⟩ ∈ ℤ` for all `u, v ∈ ℤX` (integrality of `√2 · ℤX`),
    2. `⟨u, u⟩ ∈ ℤ_{\ge 0}` for all `u ∈ ℤX` (evenness of `√2 · ℤX`), and
    3. every nonzero `u ∈ ℤX` satisfies `⟨u, u⟩ ≥ 1` (exact minimal squared norm `2` in `√2 · ℤX`). -/
theorem e8_optimal_zspan_even_integral_oring {R : Type} (O : ORing R)
    (X : List (Fin 8 → R)) (hK : IsUnitKissingRing 8 O X) (hLen : X.length = 240) :
    (∀ L1 L2 : List (Int × (Fin 8 → R)),
      (∀ p ∈ L1, p.2 ∈ X) → (∀ p ∈ L2, p.2 ∈ X) →
      ∃ z : Int, O.toCRing.rZMul 2 (O.toCRing.dot 8 (zComb O.toCRing 8 L1) (zComb O.toCRing 8 L2)) =
        O.toCRing.ofInt z) ∧
    (∀ L : List (Int × (Fin 8 → R)), (∀ p ∈ L, p.2 ∈ X) →
      (∃ k : Int, O.toCRing.dot 8 (zComb O.toCRing 8 L) (zComb O.toCRing 8 L) = O.toCRing.ofInt k ∧ 0 ≤ k) ∧
      ((∃ i : Fin 8, zComb O.toCRing 8 L i ≠ O.zero) →
        O.le O.one (O.toCRing.dot 8 (zComb O.toCRing 8 L) (zComb O.toCRing 8 L)))) := by
  have hBS := bannai_sloane_e8_oring O X hK hLen
  have hInt : ∀ x ∈ X, ∀ y ∈ X, ∃ z : Int, O.toCRing.rZMul 2 (O.toCRing.dot 8 x y) = O.toCRing.ofInt z := by
    intro x hx y hy
    match decEqVec O.decEq 8 x y with
    | isTrue hxy => subst hxy; exact ⟨2, by rw [hK.1 x hx]; rfl⟩
    | isFalse hne =>
      rcases hBS.1 x hx y hy hne with h1 | h2 | h3 | h4
      · exact ⟨-2, h1⟩
      · exact ⟨-1, h2⟩
      · exact ⟨0, h3⟩
      · exact ⟨1, h4⟩
  have hgen := zComb_integral_and_even O 8 2 1 (by decide) (by decide) X hK.1 hInt
  refine ⟨hgen.1, fun L hL => ?_⟩
  have ⟨⟨k, hk, hnn⟩, hmin⟩ := hgen.2 L hL
  rw [O.toCRing.rZMul_one] at hk hmin
  exact ⟨⟨k, hk, hnn⟩, hmin⟩

/-- **Integral Even-Lattice Corollary for Leech `Λ₂₄` (`d = 24, |X| = 196,560`) over Every `ORing R`:**
    For any optimal 196,560-point kissing configuration `X ⊂ S²³(R)`, its `ℤ`-span satisfies:
    1. `4 ⟨u, v⟩ ∈ ℤ` for all `u, v ∈ ℤX` (integrality of `2 · ℤX`),
    2. `2 ⟨u, u⟩ ∈ ℤ_{\ge 0}` for all `u ∈ ℤX` (evenness of `2 · ℤX`, i.e. `4 ⟨u, u⟩ ∈ 2ℤ`), and
    3. every nonzero `u ∈ ℤX` satisfies `2 ⟨u, u⟩ ≥ 1` (`4 ⟨u, u⟩ ≥ 2`). -/
theorem leech24_optimal_zspan_even_integral_oring {R : Type} (O : ORing R)
    (X : List (Fin 24 → R)) (hK : IsUnitKissingRing 24 O X) (hLen : X.length = 196560) :
    (∀ L1 L2 : List (Int × (Fin 24 → R)),
      (∀ p ∈ L1, p.2 ∈ X) → (∀ p ∈ L2, p.2 ∈ X) →
      ∃ z : Int, O.toCRing.rZMul 4 (O.toCRing.dot 24 (zComb O.toCRing 24 L1) (zComb O.toCRing 24 L2)) =
        O.toCRing.ofInt z) ∧
    (∀ L : List (Int × (Fin 24 → R)), (∀ p ∈ L, p.2 ∈ X) →
      (∃ k : Int, O.toCRing.rZMul 2 (O.toCRing.dot 24 (zComb O.toCRing 24 L) (zComb O.toCRing 24 L)) =
        O.toCRing.ofInt k ∧ 0 ≤ k) ∧
      ((∃ i : Fin 24, zComb O.toCRing 24 L i ≠ O.zero) →
        O.le O.one (O.toCRing.rZMul 2 (O.toCRing.dot 24 (zComb O.toCRing 24 L) (zComb O.toCRing 24 L))))) := by
  have hBS := bannai_sloane_leech24_oring O X hK hLen
  have hInt : ∀ x ∈ X, ∀ y ∈ X, ∃ z : Int, O.toCRing.rZMul 4 (O.toCRing.dot 24 x y) = O.toCRing.ofInt z := by
    intro x hx y hy
    match decEqVec O.decEq 24 x y with
    | isTrue hxy => subst hxy; exact ⟨4, by rw [hK.1 x hx]; rfl⟩
    | isFalse hne =>
      rcases hBS.1 x hx y hy hne with h1 | h2 | h3 | h4 | h5 | h6
      · exact ⟨-4, h1⟩
      · exact ⟨-2, h2⟩
      · exact ⟨-1, h3⟩
      · exact ⟨0, h4⟩
      · exact ⟨1, h5⟩
      · exact ⟨2, h6⟩
  exact zComb_integral_and_even O 24 4 2 (by decide) (by decide) X hK.1 hInt

-- ============================================================================
-- Section 9: Grand Unified All-Known-Dimensions Theorem (`d = 1, 2, 4, 8, 24`)
-- ============================================================================

/-- **Grand Unified Kissing Number Theorem over Every Linearly Ordered Field `F : OField K`:**
    Unifies exact kissing numbers in `d = 1` (`τ = 2`), `d = 2` (`τ ≤ 6`, exact iff `√3 ∈ K`),
    `d = 4` (`τ = 24`), `d = 8` (`τ = 240`), and `d = 24` (`τ = 196,560`).
    See `bannai_sloane_d2_oring`, `bannai_sloane_e8_oring`, and `bannai_sloane_leech24_oring`
    above for the accompanying spherical-design and antipodality rigidity theorems. -/
theorem unified_kissing_grand_theorem_ofield {K : Type} (F : OField K) :
    ((∀ X : List (Fin 1 → K), IsUnitKissing 1 F X → X.length ≤ 2) ∧
     (∃ X : List (Fin 1 → K), IsUnitKissing 1 F X ∧ X.length = 2)) ∧
    ((∀ X : List (Fin 2 → K), IsUnitKissing 2 F X → X.length ≤ 6) ∧
     ((∃ X : List (Fin 2 → K), IsUnitKissing 2 F X ∧ X.length = 6) ↔
      (∃ s : K, F.mul s s = F.toCRing.ofInt 3))) ∧
    ((∀ X : List (Fin 4 → K), IsUnitKissing 4 F X → X.length ≤ 24) ∧
     (∃ X : List (Fin 4 → K), IsUnitKissing 4 F X ∧ X.length = 24)) ∧
    ((∀ X : List (Fin 8 → K), IsUnitKissing 8 F X → X.length ≤ 240) ∧
     (∃ X : List (Fin 8 → K), IsUnitKissing 8 F X ∧ X.length = 240)) ∧
    ((∀ X : List (Fin 24 → K), IsUnitKissing 24 F X → X.length ≤ 196560) ∧
     (∃ X : List (Fin 24 → K), IsUnitKissing 24 F X ∧ X.length = 196560)) :=
  ⟨kissing1_eq_2_ofield F,
   ⟨kissing2_le_6_ofield F, kissing2_attained_iff_sqrt3_ofield F⟩,
   kissing4_eq_24_ofield F,
   kissing8_eq_240_ofield F,
   kissing24_eq_196560_ofield F⟩

end UnifiedKissing
