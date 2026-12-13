-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AllLCert.lean
  Standalone Choice-Free (Init-only, 0 Mathlib, 0 Classical.choice, 0 sorry, 0 native_decide)
  Lean 4 (v4.34.1) Formalization of Explicit All-L >= 3 Deterministic Non-Tightness Instances
  for the MRA Circulant Doubly Nonnegative SDP Relaxation (Bandeira 2016, Eq. 115).

  Verification boundary:
  - Sections 1-6 formalize Theorem A universally for every L >= 3: explicit deterministic
    n = 3 non-MRA integer instances Y^(L) (whose rows are NOT cyclic shifts of a single
    signal), an explicit rational block-circulant matrix X^(L) satisfying every Eq. (115)
    constraint (with PSD proved over integer test vectors v in (Z^L)^3; standard Z -> Q -> R
    extension by homogeneity and continuity lives in the paper prose), exact OPT_int(Y^(L)) = 657,
    and strict gap Tr(C^(L) X^(L)) - 657 = 105/64 + 961*3^(L-2)/(64*(4^L - 3^L)) > 0.
  - Theorem A does NOT resolve Bandeira Open Problem 10.3 (which asks about high-probability
    tightness as n -> infinity under single-signal Gaussian MRA; noise-free MRA is always tight).
  - Section 7 contains ONLY five standalone elementary integer inequalities used as auxiliary
    arithmetic steps in the paper-only analytic arguments; it does NOT formalize Gaussian
    expectations, kernel matrices, OPT_int^pop, Theorem B, Theorem C, or mixture extensions.
-/

namespace BandeiraAllL

/-! ### Section 1: Finite Sums over `Nat`, Integer Ring Helpers, and Modular Shift Arithmetic -/

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumNat, ih]

theorem sumNat_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_sub (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i - g i) = sumNat n f - sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Int.mul_add]

theorem sumNat_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumNat n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumNat_single (n k : Nat) (c : Int) (hk : k < n) :
    sumNat n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hmk : m = k
    · subst hmk
      have hzero : sumNat m (fun i => if i = m then c else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0)]
        · exact sumNat_zero m
        · intro i hi
          have hne : i ≠ m := Nat.ne_of_lt hi
          simp [hne]
      rw [hzero]; simp
    · have hklt : k < m := by omega
      rw [ih hklt]; simp [hmk]

theorem sumNat_succ_shift (m : Nat) (f : Nat → Int) :
    f 0 + sumNat m (fun i => f (i + 1)) = sumNat (m + 1) f := by
  induction m with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat] at ih ⊢; omega

theorem sumNat_shift1 (L : Nat) (hL : L ≥ 1) (f : Nat → Int) :
    sumNat L (fun i => f ((i + 1) % L)) = sumNat L f := by
  cases L with
  | zero => omega
  | succ m =>
    simp only [sumNat]
    have h1 : sumNat m (fun i => f ((i + 1) % (m + 1))) = sumNat m (fun i => f (i + 1)) := by
      apply sumNat_congr
      intro i hi
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)]
    rw [h1, Nat.mod_self]
    have h2 := sumNat_succ_shift m f
    simp only [sumNat] at h2 ⊢
    omega

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumNat]; rw [sumNat_zero]
  | succ k ih => simp only [sumNat, ih, ← sumNat_add]

-- Tiny choice-free integer multiplication rearrangement helpers
theorem int_mul_D2_a (a b D x : Int) : a * D * (b * D * x) = (a * b) * (D * D * x) := by
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc a D b, Int.mul_comm D b,
      ← Int.mul_assoc a b D, Int.mul_assoc (a * b) D D, Int.mul_assoc (a * b) (D * D) x]

theorem int_mul_D2_b (a b D x : Int) : a * D * D * (b * x) = (a * b) * (D * D * x) := by
  rw [Int.mul_assoc a D D, Int.mul_comm a (D * D), Int.mul_assoc (D * D) a (b * x),
      ← Int.mul_assoc a b x, Int.mul_comm (D * D) (a * b * x),
      Int.mul_assoc (a * b) x (D * D), Int.mul_comm x (D * D)]

theorem int_mul_D2_c (a b c D x : Int) : a * D * (b * (c * D * x)) = (a * b * c) * (D * D * x) := by
  rw [← Int.mul_assoc b (c * D) x, ← Int.mul_assoc b c D, int_mul_D2_a a (b * c) D x, ← Int.mul_assoc a b c]

theorem int_mul_D2_e (p q D x : Int) : D * (p * (q * D * x)) = (p * q) * (D * D * x) := by
  have h := int_mul_D2_c 1 p q D x
  simp only [Int.one_mul] at h
  exact h

theorem int_mul_3l (a b c : Int) : a * (b * c) = (a * b) * c := (Int.mul_assoc a b c).symm

theorem int_mul_swap12 (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

/-! ### Section 2: Inner Product, Squared Norm, and Cyclic Shift Operators on `Z^L` -/

def dot (L : Nat) (u v : Nat → Int) : Int :=
  sumNat L (fun i => u i * v i)

def normSq (L : Nat) (u : Nat → Int) : Int :=
  dot L u u

def rot1 (L : Nat) (v : Nat → Int) : Nat → Int :=
  fun i => v ((i + L - 1) % L)

def rotM1 (L : Nat) (v : Nat → Int) : Nat → Int :=
  fun i => v ((i + 1) % L)

def shiftPow (L : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, v => v
  | s + 1, v => rot1 L (shiftPow L s v)

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]; exact Int.mul_nonneg hneg hneg

theorem normSq_nonneg (L : Nat) (u : Nat → Int) : 0 ≤ normSq L u := by
  apply sumNat_nonneg; intro i _; exact int_sq_nonneg (u i)

theorem dot_comm (L : Nat) (u v : Nat → Int) : dot L u v = dot L v u := by
  apply sumNat_congr; intro i _; exact Int.mul_comm (u i) (v i)

theorem dot_congr_left {L : Nat} {u1 u2 v : Nat → Int} (h : ∀ i, i < L → u1 i = u2 i) :
    dot L u1 v = dot L u2 v := by
  apply sumNat_congr; intro i hi; rw [h i hi]

theorem dot_congr_right {L : Nat} {u v1 v2 : Nat → Int} (h : ∀ i, i < L → v1 i = v2 i) :
    dot L u v1 = dot L u v2 := by
  apply sumNat_congr; intro i hi; rw [h i hi]

theorem dot_add_left (L : Nat) (u1 u2 v : Nat → Int) :
    dot L (fun i => u1 i + u2 i) v = dot L u1 v + dot L u2 v := by
  unfold dot; rw [← sumNat_add]; apply sumNat_congr; intro i _; exact Int.add_mul _ _ _

theorem dot_add_right (L : Nat) (u v1 v2 : Nat → Int) :
    dot L u (fun i => v1 i + v2 i) = dot L u v1 + dot L u v2 := by
  rw [dot_comm, dot_add_left, dot_comm L v1 u, dot_comm L v2 u]

theorem dot_sub_left (L : Nat) (u1 u2 v : Nat → Int) :
    dot L (fun i => u1 i - u2 i) v = dot L u1 v - dot L u2 v := by
  unfold dot; rw [← sumNat_sub]; apply sumNat_congr; intro i _; exact Int.sub_mul _ _ _

theorem dot_sub_right (L : Nat) (u v1 v2 : Nat → Int) :
    dot L u (fun i => v1 i - v2 i) = dot L u v1 - dot L u v2 := by
  rw [dot_comm, dot_sub_left, dot_comm L v1 u, dot_comm L v2 u]

theorem dot_scale_left (L : Nat) (c : Int) (u v : Nat → Int) :
    dot L (fun i => c * u i) v = c * dot L u v := by
  unfold dot; rw [← sumNat_mul_left]; apply sumNat_congr; intro i _; exact Int.mul_assoc _ _ _

theorem dot_scale_right (L : Nat) (c : Int) (u v : Nat → Int) :
    dot L u (fun i => c * v i) = c * dot L u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem mod_pred_succ (L i : Nat) (hL : L ≥ 1) (hi : i < L) :
    ((i + L - 1) % L + 1) % L = i := by
  by_cases h0 : i = 0
  · subst h0
    have hlt : L - 1 < L := by omega
    rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have hsub : i + L - 1 = (i - 1) + L := by omega
    have hlt : i - 1 < L := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have hadd : i - 1 + 1 = i := by omega
    rw [hadd, Nat.mod_eq_of_lt hi]

theorem mod_succ_pred (L i : Nat) (hL : L ≥ 1) (hi : i < L) :
    ((i + 1) % L + L - 1) % L = i := by
  by_cases hlast : i + 1 = L
  · have hlt : L - 1 < L := by omega
    rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : i + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : i + 1 + L - 1 = i + L := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem rotM1_rot1 (L : Nat) (hL : L ≥ 1) (v : Nat → Int) (i : Nat) (hi : i < L) :
    rotM1 L (rot1 L v) i = v i := by
  simp only [rotM1, rot1]; rw [mod_succ_pred L i hL hi]

theorem rot1_rotM1 (L : Nat) (hL : L ≥ 1) (v : Nat → Int) (i : Nat) (hi : i < L) :
    rot1 L (rotM1 L v) i = v i := by
  simp only [rotM1, rot1]; rw [mod_pred_succ L i hL hi]

theorem dot_rotM1_rotM1 (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L (rotM1 L u) (rotM1 L v) = dot L u v := by
  unfold dot rotM1; exact sumNat_shift1 L hL (fun i => u i * v i)

theorem dot_rot1_left (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L (rot1 L u) v = dot L u (rotM1 L v) := by
  rw [← dot_rotM1_rotM1 L hL (rot1 L u) v]
  apply dot_congr_left; intro i hi; exact rotM1_rot1 L hL u i hi

theorem dot_rot1_right (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L u (rot1 L v) = dot L (rotM1 L u) v := by
  rw [dot_comm, dot_rot1_left L hL, dot_comm]

theorem dot_rot1_rot1 (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L (rot1 L u) (rot1 L v) = dot L u v := by
  rw [dot_rot1_left L hL]; apply dot_congr_right; intro i hi; exact rotM1_rot1 L hL v i hi

theorem shiftPow_eval (L : Nat) (hL : L ≥ 1) (s : Nat) (v : Nat → Int) :
    ∀ i, i < L → shiftPow L s v i = v ((i + L - s % L) % L) := by
  induction s with
  | zero =>
    intro i hi
    simp only [shiftPow, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    intro i hi
    simp only [shiftPow, rot1]
    have hlt : (i + L - 1) % L < L := Nat.mod_lt _ (by omega)
    rw [ih ((i + L - 1) % L) hlt]
    congr 1
    have hk : k % L < L := Nat.mod_lt k (by omega)
    by_cases h1 : k % L + 1 = L
    · have hmod : (k + 1) % L = 0 := by
        by_cases hL1 : L = 1
        · subst hL1; exact Nat.mod_one (k + 1)
        · have h1lt : 1 < L := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt, h1, Nat.mod_self]
      rw [hmod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hstep : (i + L - 1) % L + L - k % L = (i + L - 1) % L + 1 := by omega
      rw [hstep, mod_pred_succ L i hL hi]
    · have hlt2 : k % L + 1 < L := by omega
      have hmod : (k + 1) % L = k % L + 1 := by
        have h1lt : 1 < L := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      by_cases hi0 : i = 0
      · subst hi0
        have hltL : L - 1 < L := by omega
        rw [Nat.zero_add, Nat.mod_eq_of_lt hltL]
        have hb : L - 1 + L - k % L = (L - (k % L + 1)) + L := by omega
        rw [hb, Nat.add_mod_right]
      · have ha : (i + L - 1) % L = i - 1 := by
          have h1s : i + L - 1 = (i - 1) + L := by omega
          have hlti : i - 1 < L := by omega
          rw [h1s, Nat.add_mod_right, Nat.mod_eq_of_lt hlti]
        rw [ha]
        have hb : i - 1 + L - k % L = i + L - (k % L + 1) := by omega
        rw [hb]

theorem shiftPow_L (L : Nat) (hL : L ≥ 1) (v : Nat → Int) (i : Nat) (hi : i < L) :
    shiftPow L L v i = v i := by
  rw [shiftPow_eval L hL L v i hi, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem shiftPow_add (L : Nat) (a b : Nat) (v : Nat → Int) :
    shiftPow L (a + b) v = shiftPow L a (shiftPow L b v) := by
  induction a with
  | zero => simp [shiftPow]
  | succ k ih =>
    have : k + 1 + b = (k + b) + 1 := by omega
    rw [this]; simp only [shiftPow, ih]

theorem rot1_shiftPow_comm (L s : Nat) (v : Nat → Int) :
    rot1 L (shiftPow L s v) = shiftPow L s (rot1 L v) := by
  have h1 : shiftPow L (s + 1) v = rot1 L (shiftPow L s v) := rfl
  rw [← h1, shiftPow_add L s 1 v]; rfl

theorem shiftPow_scale (L s : Nat) (c : Int) (v : Nat → Int) :
    shiftPow L s (fun i => c * v i) = fun i => c * shiftPow L s v i := by
  induction s with
  | zero => rfl
  | succ k ih => funext i; simp only [shiftPow, rot1, ih]

theorem shiftPow_add_vec (L s : Nat) (u v : Nat → Int) :
    shiftPow L s (fun i => u i + v i) = fun i => shiftPow L s u i + shiftPow L s v i := by
  induction s with
  | zero => rfl
  | succ k ih => funext i; simp only [shiftPow, rot1, ih]

theorem shiftPow_pred_eq_rotM1 (L : Nat) (hL : L ≥ 1) (v : Nat → Int) (i : Nat) (hi : i < L) :
    shiftPow L (L - 1) v i = rotM1 L v i := by
  rw [shiftPow_eval L hL (L - 1) v i hi]
  unfold rotM1
  have hlt : L - 1 < L := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have harg : i + L - (L - 1) = i + 1 := by omega
  rw [harg]

/-! ### Section 3: The Universal Wrapped-Geometric Operator `Q_tilde` over `Z[Z/LZ]` -/

def D_L (L : Nat) : Int :=
  (4 : Int) ^ L - (3 : Int) ^ L

def qWeight (L r : Nat) : Int :=
  (3 : Int) ^ r * (4 : Int) ^ (L - r)

def qOp (L : Nat) (v : Nat → Int) : Nat → Int :=
  fun i => sumNat L (fun r => qWeight L r * shiftPow L r v i)

theorem pow3_pos (n : Nat) : (0 : Int) < (3 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow3_lt_pow4 (L : Nat) (hL : L ≥ 1) : (3 : Int) ^ L < (4 : Int) ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hkm := ih (by omega)
      have h3p := pow3_pos (m + 1)
      rw [Int.pow_succ, Int.pow_succ]
      omega

theorem D_L_pos (L : Nat) (hL : L ≥ 1) : 0 < D_L L := by
  unfold D_L; have h := pow3_lt_pow4 L hL; omega

theorem pow_int_nonneg (a : Int) (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha

theorem qWeight_nonneg (L r : Nat) : 0 ≤ qWeight L r := by
  unfold qWeight
  exact Int.mul_nonneg (pow_int_nonneg 3 (by decide) r) (pow_int_nonneg 4 (by decide) (L - r))

theorem sum_qWeight_prefix (L k : Nat) (hk : k ≤ L) :
    sumNat k (fun r => qWeight L r) = (4 : Int) ^ (L + 1) - (3 : Int) ^ k * (4 : Int) ^ (L + 1 - k) := by
  induction k with
  | zero => simp [sumNat]
  | succ m ih =>
    have hm : m ≤ L := by omega
    simp only [sumNat]
    rw [ih hm]
    unfold qWeight
    have hexp : L + 1 - m = (L - m) + 1 := by omega
    have hexp2 : L + 1 - (m + 1) = L - m := by omega
    rw [hexp, hexp2, Int.pow_succ (4 : Int) (L - m), Int.pow_succ (3 : Int) m]
    have hmul : (3 : Int) ^ m * ((4 : Int) ^ (L - m) * 4) = 4 * ((3 : Int) ^ m * (4 : Int) ^ (L - m)) := by
      rw [Int.mul_comm ((4 : Int) ^ (L - m)) 4, ← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ m) 4, Int.mul_assoc]
    have hmul2 : ((3 : Int) ^ m * 3) * (4 : Int) ^ (L - m) = 3 * ((3 : Int) ^ m * (4 : Int) ^ (L - m)) := by
      rw [Int.mul_comm ((3 : Int) ^ m) 3, Int.mul_assoc]
    rw [hmul, hmul2]; omega

theorem sum_qWeight (L : Nat) :
    sumNat L (fun r => qWeight L r) = 4 * D_L L := by
  rw [sum_qWeight_prefix L L (Nat.le_refl L)]
  have h1 : L + 1 - L = 1 := by omega
  rw [h1, Int.pow_succ, Int.pow_one]
  unfold D_L; omega

theorem qOp_rot1_comm (L : Nat) (v : Nat → Int) (i : Nat) :
    rot1 L (qOp L v) i = qOp L (rot1 L v) i := by
  change sumNat L (fun r => qWeight L r * rot1 L (shiftPow L r v) i) =
         sumNat L (fun r => qWeight L r * shiftPow L r (rot1 L v) i)
  apply sumNat_congr
  intro r _
  rw [rot1_shiftPow_comm L r v]

theorem qOp_telescoping_prefix (L k : Nat) (hk : k ≤ L) (v : Nat → Int) (i : Nat) :
    sumNat k (fun r => 4 * qWeight L r * shiftPow L r v i) -
    sumNat k (fun r => 3 * qWeight L r * shiftPow L (r + 1) v i) =
    (4 : Int) ^ (L + 1) * v i - 4 * (3 : Int) ^ k * (4 : Int) ^ (L - k) * shiftPow L k v i := by
  induction k with
  | zero =>
    simp only [sumNat, shiftPow, Int.pow_zero, Int.mul_one, Nat.sub_zero, Int.pow_succ]
    rw [Int.mul_comm ((4 : Int) ^ L) 4]; omega
  | succ m ih =>
    have hm : m ≤ L := by omega
    simp only [sumNat]
    have hih := ih hm
    have hterm : 4 * qWeight L m * shiftPow L m v i =
        4 * (3 : Int) ^ m * (4 : Int) ^ (L - m) * shiftPow L m v i := by
      unfold qWeight; rw [Int.mul_assoc 4 ((3 : Int) ^ m) ((4 : Int) ^ (L - m))]
    have hnext : 3 * qWeight L m * shiftPow L (m + 1) v i =
        4 * (3 : Int) ^ (m + 1) * (4 : Int) ^ (L - (m + 1)) * shiftPow L (m + 1) v i := by
      unfold qWeight
      have hexp : L - m = (L - (m + 1)) + 1 := by omega
      rw [hexp, Int.pow_succ (4 : Int) (L - (m + 1)), Int.pow_succ (3 : Int) m]
      have h1 : 3 * ((3 : Int) ^ m * ((4 : Int) ^ (L - (m + 1)) * 4)) =
          4 * ((3 : Int) ^ m * 3) * (4 : Int) ^ (L - (m + 1)) := by
        rw [Int.mul_comm ((4 : Int) ^ (L - (m + 1))) 4,
            ← Int.mul_assoc ((3 : Int) ^ m) 4, ← Int.mul_assoc 3,
            Int.mul_comm 3 ((3 : Int) ^ m * 4), Int.mul_assoc ((3 : Int) ^ m) 4 3,
            Int.mul_comm 4 3, ← Int.mul_assoc ((3 : Int) ^ m) 3 4,
            Int.mul_comm ((3 : Int) ^ m * 3) 4]
      rw [h1]
    rw [hterm, hnext]; omega

/-- Master Group-Ring Inverse Identity: `(4 I - 3 R_1) Q_tilde v = 4 D_L v` for EVERY `L >= 1`. -/
theorem four_minus_three_rot1_qOp (L : Nat) (hL : L ≥ 1) (v : Nat → Int) (i : Nat) (hi : i < L) :
    4 * qOp L v i - 3 * rot1 L (qOp L v) i = 4 * D_L L * v i := by
  have h1 : 4 * qOp L v i = sumNat L (fun r => 4 * qWeight L r * shiftPow L r v i) := by
    unfold qOp; rw [← sumNat_mul_left]; apply sumNat_congr; intro r _; rw [Int.mul_assoc]
  have h2 : 3 * rot1 L (qOp L v) i = sumNat L (fun r => 3 * qWeight L r * shiftPow L (r + 1) v i) := by
    unfold rot1 qOp; rw [← sumNat_mul_left]; apply sumNat_congr; intro r _
    simp only [shiftPow, rot1]; rw [Int.mul_assoc]
  rw [h1, h2, qOp_telescoping_prefix L L (Nat.le_refl L) v i]
  rw [shiftPow_L L hL v i hi, Nat.sub_self, Int.pow_zero, Int.mul_one, Int.pow_succ]
  unfold D_L
  rw [Int.mul_comm ((4 : Int) ^ L) 4, Int.mul_sub, Int.sub_mul]

/-! ### Section 4: The Universal `3L x 3L` Circulant Matrix `X_tilde^(L)` and Bandeira Eq. (115) Constraints -/

def xCoeff (L a b s : Nat) : Int :=
  if a = b then
    if s = 0 then 128 * D_L L else 0
  else if a = 0 ∧ b = 1 then
    (if s = 0 then 56 * D_L L else 0) + (if s = L - 1 then 72 * D_L L else 0)
  else if a = 0 ∧ b = 2 then
    (if s = 0 then 56 * D_L L else 0) + (if s = 1 then 72 * D_L L else 0)
  else if a = 1 ∧ b = 2 then
    (if s = 1 then 124 * D_L L else 0) + qWeight L ((s + L - 2) % L)
  else if a = 1 ∧ b = 0 then
    (if s = 0 then 56 * D_L L else 0) + (if s = 1 then 72 * D_L L else 0)
  else if a = 2 ∧ b = 0 then
    (if s = 0 then 56 * D_L L else 0) + (if s = L - 1 then 72 * D_L L else 0)
  else if a = 2 ∧ b = 1 then
    (if s = L - 1 then 124 * D_L L else 0) + qWeight L ((L - s % L + L - 2) % L)
  else
    0

/-- (1) Entrywise Nonnegativity for all `L >= 3`. -/
theorem bandeira103_all_L_entrywise_nonneg (L : Nat) (hL : L ≥ 3) (a b s : Nat) :
    0 ≤ xCoeff L a b s := by
  have hD : 0 ≤ D_L L := Int.le_of_lt (D_L_pos L (by omega))
  have hq1 : 0 ≤ qWeight L ((s + L - 2) % L) := qWeight_nonneg L _
  have hq2 : 0 ≤ qWeight L ((L - s % L + L - 2) % L) := qWeight_nonneg L _
  unfold xCoeff
  repeat (first | split | omega)

/-- (2) Diagonal Identity Blocks for all `L >= 3`. -/
theorem bandeira103_all_L_diag_identity (L : Nat) (a s : Nat) :
    xCoeff L a a s = if s = 0 then 128 * D_L L else 0 := by
  simp [xCoeff]

def negMod (L s : Nat) : Nat := (L - s % L) % L

theorem negMod_zero (L : Nat) : negMod L 0 = 0 := by
  simp [negMod, Nat.mod_self]

theorem negMod_eq_zero_iff (L s : Nat) (hs : s < L) : negMod L s = 0 ↔ s = 0 := by
  unfold negMod; rw [Nat.mod_eq_of_lt hs]
  constructor
  · intro h; by_cases hs0 : s = 0
    · exact hs0
    · have hlt : L - s < L := by omega
      rw [Nat.mod_eq_of_lt hlt] at h; omega
  · intro h; subst h; simp

theorem negMod_eq_one_iff (L s : Nat) (hL : L ≥ 3) (hs : s < L) : negMod L s = 1 ↔ s = L - 1 := by
  unfold negMod; rw [Nat.mod_eq_of_lt hs]
  constructor
  · intro h; by_cases hs0 : s = 0
    · subst hs0; simp at h
    · have hlt : L - s < L := by omega
      rw [Nat.mod_eq_of_lt hlt] at h; omega
  · intro h; subst h
    have h1 : L - (L - 1) = 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem negMod_eq_pred_iff (L s : Nat) (hL : L ≥ 3) (hs : s < L) : negMod L s = L - 1 ↔ s = 1 := by
  unfold negMod; rw [Nat.mod_eq_of_lt hs]
  constructor
  · intro h; by_cases hs0 : s = 0
    · subst hs0; simp at h; omega
    · have hlt : L - s < L := by omega
      rw [Nat.mod_eq_of_lt hlt] at h; omega
  · intro h; subst h; rw [Nat.mod_eq_of_lt (by omega)]

/-- (3) Exact Circulant Block Symmetry for all `L >= 3`. -/
theorem bandeira103_all_L_symmetry (L : Nat) (hL : L ≥ 3) (a b s : Nat)
    (ha : a < 3) (hb : b < 3) (hs : s < L) :
    xCoeff L b a s = xCoeff L a b (negMod L s) := by
  have h0 := negMod_eq_zero_iff L s hs
  have h1 := negMod_eq_one_iff L s hL hs
  have hp := negMod_eq_pred_iff L s hL hs
  have hq_idx : (L - s % L + L - 2) % L = (negMod L s + L - 2) % L := by
    unfold negMod; rw [Nat.mod_eq_of_lt hs]
    by_cases hs0 : s = 0
    · subst hs0; simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      have : L + L - 2 = (L - 2) + L := by omega
      rw [this, Nat.add_mod_right]
    · have hlt : L - s < L := by omega
      rw [Nat.mod_eq_of_lt hlt]
  have hq_idx2 : (L - negMod L s % L + L - 2) % L = (s + L - 2) % L := by
    have hnm_lt : negMod L s < L := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hnm_lt]
    unfold negMod; rw [Nat.mod_eq_of_lt hs]
    by_cases hs0 : s = 0
    · subst hs0; simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      have : L + L - 2 = (L - 2) + L := by omega
      rw [this, Nat.add_mod_right]
    · have hlt : L - s < L := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : L - (L - s) = s := by omega
      rw [this]
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
  · simp [xCoeff, h0]
  · simp [xCoeff, h0, hp]
  · simp [xCoeff, h0, h1]
  · simp [xCoeff, h0, h1]
  · simp [xCoeff, h0]
  · simp [xCoeff, h1, hq_idx]
  · simp [xCoeff, h0, hp]
  · simp [xCoeff, hp, hq_idx2]
  · simp [xCoeff, h0]

theorem sumNat_shift_qWeight (L : Nat) (hL : L ≥ 3) :
    sumNat L (fun s => qWeight L ((s + L - 2) % L)) = 4 * D_L L := by
  have step1 := sumNat_shift1 L (by omega) (fun s => qWeight L ((s + L - 2) % L))
  have step2 := sumNat_shift1 L (by omega) (fun s => qWeight L (((s + 1) % L + L - 2) % L))
  have heq : sumNat L (fun s => qWeight L ((((s + 1) % L + 1) % L + L - 2) % L)) =
             sumNat L (fun s => qWeight L s) := by
    apply sumNat_congr
    intro s hs
    congr 1
    have h1lt : 1 < L := by omega
    have hmod2 : ((s + 1) % L + 1) % L = (s + 2) % L := by
      have ha : (s + 1) % L = (s % L + 1 % L) % L := Nat.add_mod s 1 L
      rw [Nat.add_mod ((s + 1) % L) 1 L, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
      have hb : (s + 2) % L = ((s + 1) % L + 1 % L) % L := Nat.add_mod (s + 1) 1 L
      rw [hb, Nat.mod_eq_of_lt h1lt, Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
    rw [hmod2]
    by_cases hlt : s + 2 < L
    · rw [Nat.mod_eq_of_lt hlt]
      have : s + 2 + L - 2 = s + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have hlt2 : s + 2 - L < L := by omega
      have hmod : (s + 2) % L = s + 2 - L := by
        have hsplit : s + 2 = (s + 2 - L) + L := by omega
        conv => lhs; rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have : s + 2 - L + L - 2 = s := by omega
      rw [this, Nat.mod_eq_of_lt hs]
  rw [← step1, ← step2, heq, sum_qWeight L]

theorem sumNat_negMod (L : Nat) (hL : L ≥ 1) (f : Nat → Int) :
    sumNat L (fun s => f (negMod L s)) = sumNat L f := by
  have hrev : ∀ k, k ≤ L - 1 →
      sumNat k (fun j => f (L - 1 - j)) = sumNat k (fun j => f (L - k + j)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hmk
      have h1 : sumNat (m + 1) (fun j => f (L - 1 - j)) =
          sumNat m (fun j => f (L - 1 - j)) + f (L - 1 - m) := rfl
      rw [h1, ih (by omega)]
      have h2 := sumNat_succ_shift m (fun j => f (L - (m + 1) + j))
      have hshift : sumNat m (fun j => f (L - (m + 1) + (j + 1))) =
          sumNat m (fun j => f (L - m + j)) := by
        apply sumNat_congr; intro j _; congr 1; omega
      rw [hshift] at h2
      have h0 : L - (m + 1) + 0 = L - 1 - m := by omega
      rw [h0] at h2; omega
  cases L with
  | zero => omega
  | succ m =>
    have hL1 : sumNat (m + 1) (fun s => f (negMod (m + 1) s)) =
        f (negMod (m + 1) 0) + sumNat m (fun j => f (negMod (m + 1) (j + 1))) := by
      rw [← sumNat_succ_shift]
    rw [hL1, negMod_zero (m + 1)]
    have hneg : sumNat m (fun j => f (negMod (m + 1) (j + 1))) =
        sumNat m (fun j => f (m - j)) := by
      apply sumNat_congr
      intro j hj
      congr 1
      unfold negMod
      rw [Nat.mod_eq_of_lt (by omega : j + 1 < m + 1)]
      have hlt : m + 1 - (j + 1) < m + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    rw [hneg]
    have hr := hrev m (by omega)
    have hr1 : sumNat m (fun j => f (m + 1 - 1 - j)) = sumNat m (fun j => f (m - j)) := by
      apply sumNat_congr; intro j _; congr 1
    have hr2 : sumNat m (fun j => f (m + 1 - m + j)) = sumNat m (fun j => f (j + 1)) := by
      apply sumNat_congr; intro j _; congr 1; omega
    rw [hr1, hr2] at hr
    rw [hr, sumNat_succ_shift]

/-- (4) Constant Row Sums `= 128 * D_L` for all `L >= 3` and `a, b < 3`. -/
theorem bandeira103_all_L_row_sums (L : Nat) (hL : L ≥ 3) (a b : Nat) (ha : a < 3) (hb : b < 3) :
    sumNat L (fun s => xCoeff L a b s) = 128 * D_L L := by
  have h_one : 1 < L := by omega
  have h_pred : L - 1 < L := by omega
  have h_zero : 0 < L := by omega
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
  · simp only [xCoeff, ↓reduceIte]; exact sumNat_single L 0 (128 * D_L L) h_zero
  · have h : sumNat L (fun s => xCoeff L 0 1 s) =
        sumNat L (fun s => (if s = 0 then 56 * D_L L else 0) + (if s = L - 1 then 72 * D_L L else 0)) := by
      apply sumNat_congr; intro s _; simp [xCoeff]
    rw [h, sumNat_add, sumNat_single L 0 _ h_zero, sumNat_single L (L - 1) _ h_pred]; omega
  · have h : sumNat L (fun s => xCoeff L 0 2 s) =
        sumNat L (fun s => (if s = 0 then 56 * D_L L else 0) + (if s = 1 then 72 * D_L L else 0)) := by
      apply sumNat_congr; intro s _; simp [xCoeff]
    rw [h, sumNat_add, sumNat_single L 0 _ h_zero, sumNat_single L 1 _ h_one]; omega
  · have h : sumNat L (fun s => xCoeff L 1 0 s) =
        sumNat L (fun s => (if s = 0 then 56 * D_L L else 0) + (if s = 1 then 72 * D_L L else 0)) := by
      apply sumNat_congr; intro s _; simp [xCoeff]
    rw [h, sumNat_add, sumNat_single L 0 _ h_zero, sumNat_single L 1 _ h_one]; omega
  · simp only [xCoeff, ↓reduceIte]; exact sumNat_single L 0 (128 * D_L L) h_zero
  · have h : sumNat L (fun s => xCoeff L 1 2 s) =
        sumNat L (fun s => (if s = 1 then 124 * D_L L else 0) + qWeight L ((s + L - 2) % L)) := by
      apply sumNat_congr; intro s _; simp [xCoeff]
    rw [h, sumNat_add, sumNat_single L 1 (124 * D_L L) h_one, sumNat_shift_qWeight L hL]; omega
  · have h : sumNat L (fun s => xCoeff L 2 0 s) =
        sumNat L (fun s => (if s = 0 then 56 * D_L L else 0) + (if s = L - 1 then 72 * D_L L else 0)) := by
      apply sumNat_congr; intro s _; simp [xCoeff]
    rw [h, sumNat_add, sumNat_single L 0 _ h_zero, sumNat_single L (L - 1) _ h_pred]; omega
  · have hsym : sumNat L (fun s => xCoeff L 2 1 s) = sumNat L (fun s => xCoeff L 1 2 (negMod L s)) := by
      apply sumNat_congr; intro s hs
      exact bandeira103_all_L_symmetry L hL 1 2 s (by omega) (by omega) hs
    rw [hsym, sumNat_negMod L (by omega) (fun s => xCoeff L 1 2 s)]
    have h : sumNat L (fun s => xCoeff L 1 2 s) =
        sumNat L (fun s => (if s = 1 then 124 * D_L L else 0) + qWeight L ((s + L - 2) % L)) := by
      apply sumNat_congr; intro s _; simp [xCoeff]
    rw [h, sumNat_add, sumNat_single L 1 (124 * D_L L) h_one, sumNat_shift_qWeight L hL]; omega
  · simp only [xCoeff, ↓reduceIte]; exact sumNat_single L 0 (128 * D_L L) h_zero

/-! ### Section 5: Universal All-`L >= 3` Positive Semidefiniteness via Exact 3-Term Group-Ring SOS -/

def blockForm (L a b : Nat) (u v : Nat → Int) : Int :=
  sumNat L (fun s => xCoeff L a b s * dot L u (shiftPow L s v))

def quadForm (L : Nat) (v0 v1 v2 : Nat → Int) : Int :=
  blockForm L 0 0 v0 v0 + blockForm L 1 1 v1 v1 + blockForm L 2 2 v2 v2 +
  2 * blockForm L 0 1 v0 v1 + 2 * blockForm L 0 2 v0 v2 + 2 * blockForm L 1 2 v1 v2

theorem blockForm_diag (L a : Nat) (hL : L ≥ 3) (v : Nat → Int) :
    blockForm L a a v v = 128 * D_L L * normSq L v := by
  unfold blockForm normSq
  have h : sumNat L (fun s => xCoeff L a a s * dot L v (shiftPow L s v)) =
      sumNat L (fun s => if s = 0 then 128 * D_L L * dot L v v else 0) := by
    apply sumNat_congr; intro s _
    rw [bandeira103_all_L_diag_identity]
    by_cases hs0 : s = 0
    · subst hs0; simp [shiftPow]
    · simp [hs0]
  rw [h, sumNat_single L 0 _ (by omega)]

theorem blockForm_01 (L : Nat) (hL : L ≥ 3) (v0 v1 : Nat → Int) :
    blockForm L 0 1 v0 v1 = 56 * D_L L * dot L v0 v1 + 72 * D_L L * dot L v0 (rotM1 L v1) := by
  unfold blockForm
  have h : sumNat L (fun s => xCoeff L 0 1 s * dot L v0 (shiftPow L s v1)) =
      sumNat L (fun s => (if s = 0 then 56 * D_L L * dot L v0 v1 else 0) +
                         (if s = L - 1 then 72 * D_L L * dot L v0 (rotM1 L v1) else 0)) := by
    apply sumNat_congr; intro s _
    have hx : xCoeff L 0 1 s = (if s = 0 then 56 * D_L L else 0) + (if s = L - 1 then 72 * D_L L else 0) := by
      simp [xCoeff]
    rw [hx, Int.add_mul]
    congr 1
    · by_cases hs0 : s = 0
      · subst hs0; simp [shiftPow]
      · simp [hs0]
    · by_cases hsp : s = L - 1
      · subst hsp; simp only [↓reduceIte]; congr 1
        apply dot_congr_right; intro i hi; exact shiftPow_pred_eq_rotM1 L (by omega) v1 i hi
      · simp [hsp]
  rw [h, sumNat_add, sumNat_single L 0 _ (by omega), sumNat_single L (L - 1) _ (by omega)]

theorem blockForm_02 (L : Nat) (hL : L ≥ 3) (v0 v2 : Nat → Int) :
    blockForm L 0 2 v0 v2 = 56 * D_L L * dot L v0 v2 + 72 * D_L L * dot L v0 (rot1 L v2) := by
  unfold blockForm
  have h : sumNat L (fun s => xCoeff L 0 2 s * dot L v0 (shiftPow L s v2)) =
      sumNat L (fun s => (if s = 0 then 56 * D_L L * dot L v0 v2 else 0) +
                         (if s = 1 then 72 * D_L L * dot L v0 (rot1 L v2) else 0)) := by
    apply sumNat_congr; intro s _
    have hx : xCoeff L 0 2 s = (if s = 0 then 56 * D_L L else 0) + (if s = 1 then 72 * D_L L else 0) := by
      simp [xCoeff]
    rw [hx, Int.add_mul]
    congr 1
    · by_cases hs0 : s = 0
      · subst hs0; simp [shiftPow]
      · simp [hs0]
    · by_cases hs1 : s = 1
      · subst hs1; simp [shiftPow]
      · simp [hs1]
  rw [h, sumNat_add, sumNat_single L 0 _ (by omega), sumNat_single L 1 _ (by omega)]

theorem blockForm_12_tail (L : Nat) (hL : L ≥ 3) (v1 v2 : Nat → Int) :
    sumNat L (fun s => qWeight L ((s + L - 2) % L) * dot L v1 (shiftPow L s v2)) =
    dot L v1 (rot1 L (rot1 L (qOp L v2))) := by
  have step1 := sumNat_shift1 L (by omega) (fun s => qWeight L ((s + L - 2) % L) * dot L v1 (shiftPow L s v2))
  have step2 := sumNat_shift1 L (by omega) (fun s => qWeight L (((s + 1) % L + L - 2) % L) * dot L v1 (shiftPow L ((s + 1) % L) v2))
  have hreidx : sumNat L (fun s => qWeight L ((((s + 1) % L + 1) % L + L - 2) % L) *
                    dot L v1 (shiftPow L (((s + 1) % L + 1) % L) v2)) =
                sumNat L (fun r => qWeight L r * dot L v1 (shiftPow L (r + 2) v2)) := by
    apply sumNat_congr
    intro r hr
    have h1lt : 1 < L := by omega
    have hmod2 : ((r + 1) % L + 1) % L = (r + 2) % L := by
      rw [Nat.add_mod ((r + 1) % L) 1 L, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
      have hb : (r + 2) % L = ((r + 1) % L + 1 % L) % L := Nat.add_mod (r + 1) 1 L
      rw [hb, Nat.mod_eq_of_lt h1lt, Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
    rw [hmod2]
    have hq : ((r + 2) % L + L - 2) % L = r := by
      by_cases hlt : r + 2 < L
      · rw [Nat.mod_eq_of_lt hlt]
        have : r + 2 + L - 2 = r + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      · have hlt2 : r + 2 - L < L := by omega
        have hmod : (r + 2) % L = r + 2 - L := by
          have hsplit : r + 2 = (r + 2 - L) + L := by omega
          conv => lhs; rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have : r + 2 - L + L - 2 = r := by omega
        rw [this, Nat.mod_eq_of_lt hr]
    rw [hq]
    congr 1
    apply dot_congr_right
    intro i hi
    rw [shiftPow_eval L (by omega) ((r + 2) % L) v2 i hi,
        shiftPow_eval L (by omega) (r + 2) v2 i hi, Nat.mod_mod]
  rw [← step1, ← step2, hreidx]
  unfold dot
  have h1 : sumNat L (fun r => qWeight L r * sumNat L (fun i => v1 i * shiftPow L (r + 2) v2 i)) =
            sumNat L (fun r => sumNat L (fun i => v1 i * (qWeight L r * shiftPow L r (rot1 L (rot1 L v2)) i))) := by
    apply sumNat_congr; intro r _
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro i _
    have hs : shiftPow L (r + 2) v2 i = shiftPow L r (rot1 L (rot1 L v2)) i := by
      rw [shiftPow_add L r 2 v2]; rfl
    rw [hs, int_mul_swap12]
  rw [h1, sumNat_swap]
  apply sumNat_congr; intro i _
  rw [sumNat_mul_left]
  congr 1
  have hfun : rot1 L (qOp L v2) = qOp L (rot1 L v2) := funext (qOp_rot1_comm L v2)
  have hboth : rot1 L (rot1 L (qOp L v2)) i = qOp L (rot1 L (rot1 L v2)) i := by
    rw [hfun]; exact qOp_rot1_comm L (rot1 L v2) i
  rw [hboth]; rfl

theorem blockForm_12 (L : Nat) (hL : L ≥ 3) (v1 v2 : Nat → Int) :
    blockForm L 1 2 v1 v2 = 124 * D_L L * dot L v1 (rot1 L v2) + dot L v1 (rot1 L (rot1 L (qOp L v2))) := by
  unfold blockForm
  have h : sumNat L (fun s => xCoeff L 1 2 s * dot L v1 (shiftPow L s v2)) =
      sumNat L (fun s => (if s = 1 then 124 * D_L L * dot L v1 (rot1 L v2) else 0) +
                         qWeight L ((s + L - 2) % L) * dot L v1 (shiftPow L s v2)) := by
    apply sumNat_congr; intro s _
    have hx : xCoeff L 1 2 s = (if s = 1 then 124 * D_L L else 0) + qWeight L ((s + L - 2) % L) := by
      simp [xCoeff]
    rw [hx, Int.add_mul]
    congr 1
    by_cases hs1 : s = 1
    · subst hs1; simp [shiftPow]
    · simp [hs1]
  rw [h, sumNat_add, sumNat_single L 1 _ (by omega), blockForm_12_tail L hL v1 v2]

/-! #### The 3 Explicit SOS Witness Vectors `sosW1`, `sosW2`, `sosW3` -/

def sosW1 (L : Nat) (v0 v1 v2 : Nat → Int) : Nat → Int :=
  fun i => 16 * v0 i + (7 * v1 i + 9 * rotM1 L v1 i) + (7 * v2 i + 9 * rot1 L v2 i)

def sosW2 (L : Nat) (v1 v2 : Nat → Int) : Nat → Int :=
  let d1 := fun i => v1 i - rot1 L v1 i
  let u2 := qOp L v2
  let du2 := fun i => u2 i - rot1 L u2 i
  fun i => 252 * D_L L * d1 i + (196 * rot1 L du2 i - 243 * rot1 L (rot1 L du2) i)

def sosW3 (L : Nat) (v2 : Nat → Int) : Nat → Int :=
  let u2 := qOp L v2
  fun i => u2 i - rot1 L u2 i

theorem normSq_add (L : Nat) (a b : Nat → Int) :
    normSq L (fun i => a i + b i) = normSq L a + 2 * dot L a b + normSq L b := by
  unfold normSq; rw [dot_add_left, dot_add_right, dot_add_right, dot_comm L b a]; omega

theorem normSq_sub (L : Nat) (a b : Nat → Int) :
    normSq L (fun i => a i - b i) = normSq L a - 2 * dot L a b + normSq L b := by
  unfold normSq; rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm L b a]; omega

theorem normSq_scale (L : Nat) (c : Int) (a : Nat → Int) :
    normSq L (fun i => c * a i) = c * c * normSq L a := by
  unfold normSq; rw [dot_scale_left, dot_scale_right, Int.mul_assoc]

theorem normSq_rot1 (L : Nat) (hL : L ≥ 1) (a : Nat → Int) :
    normSq L (rot1 L a) = normSq L a := dot_rot1_rot1 L hL a a

theorem normSq_rotM1 (L : Nat) (hL : L ≥ 1) (a : Nat → Int) :
    normSq L (rotM1 L a) = normSq L a := dot_rotM1_rotM1 L hL a a

theorem dot_u_rot1_eq_dot_u_rotM1 (L : Nat) (hL : L ≥ 1) (u : Nat → Int) :
    dot L u (rotM1 L u) = dot L u (rot1 L u) := by
  rw [← dot_rot1_left L hL u u, dot_comm]

theorem dot_rot1_rot2 (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L (rot1 L u) (rot1 L (rot1 L v)) = dot L u (rot1 L v) := dot_rot1_rot1 L hL u (rot1 L v)

theorem dot_rotM1_rot1 (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L (rotM1 L u) (rot1 L v) = dot L u (rot1 L (rot1 L v)) := by
  rw [← dot_rot1_right L hL]

theorem dot_rot1_rot3 (L : Nat) (hL : L ≥ 1) (u v : Nat → Int) :
    dot L (rot1 L u) (rot1 L (rot1 L (rot1 L v))) = dot L u (rot1 L (rot1 L v)) :=
  dot_rot1_rot1 L hL u (rot1 L (rot1 L v))

theorem dot_four_D_v2 (L : Nat) (hL : L ≥ 1) (w v2 : Nat → Int) :
    4 * D_L L * dot L w v2 = 4 * dot L w (qOp L v2) - 3 * dot L w (rot1 L (qOp L v2)) := by
  rw [← dot_scale_right, ← dot_scale_right, ← dot_scale_right, ← dot_sub_right]
  apply dot_congr_right; intro i hi
  exact (four_minus_three_rot1_qOp L hL v2 i hi).symm

theorem dot_four_D_rot1_v2 (L : Nat) (hL : L ≥ 1) (w v2 : Nat → Int) :
    4 * D_L L * dot L w (rot1 L v2) =
    4 * dot L w (rot1 L (qOp L v2)) - 3 * dot L w (rot1 L (rot1 L (qOp L v2))) := by
  rw [dot_rot1_right L hL, dot_four_D_v2 L hL (rotM1 L w) v2,
      ← dot_rot1_right L hL, ← dot_rot1_right L hL]

theorem dot_four_D_rot2_v2 (L : Nat) (hL : L ≥ 1) (w v2 : Nat → Int) :
    4 * D_L L * dot L w (rot1 L (rot1 L v2)) =
    4 * dot L w (rot1 L (rot1 L (qOp L v2))) - 3 * dot L w (rot1 L (rot1 L (rot1 L (qOp L v2)))) := by
  rw [dot_rot1_right L hL, dot_four_D_rot1_v2 L hL (rotM1 L w) v2,
      ← dot_rot1_right L hL, ← dot_rot1_right L hL]

/-- Block `(1, 2)` pure-integer polynomial identity via `u2 = qOp L v2`. -/
theorem sos_block_12_identity (L : Nat) (hL : L ≥ 3) (v1 v2 : Nat → Int) :
    let u2 := qOp L v2
    let p1 := fun i => 7 * v1 i + 9 * rotM1 L v1 i
    let p2 := fun i => 7 * v2 i + 9 * rot1 L v2 i
    let d1 := fun i => v1 i - rot1 L v1 i
    let du2 := fun i => u2 i - rot1 L u2 i
    let t2 := fun i => 196 * rot1 L du2 i - 243 * rot1 L (rot1 L du2) i
    2016 * D_L L * (124 * D_L L * dot L v1 (rot1 L v2) + dot L v1 (rot1 L (rot1 L u2))) =
    1008 * D_L L * D_L L * dot L p1 p2 + 252 * D_L L * dot L d1 t2 := by
  intro u2 p1 p2 d1 du2 t2
  have hL1 : L ≥ 1 := by omega
  have h_p1_p2 : 4 * D_L L * dot L p1 p2 =
      49 * (4 * dot L v1 u2 - 3 * dot L v1 (rot1 L u2)) +
      126 * (4 * dot L v1 (rot1 L u2) - 3 * dot L v1 (rot1 L (rot1 L u2))) +
      81 * (4 * dot L v1 (rot1 L (rot1 L u2)) - 3 * dot L v1 (rot1 L (rot1 L (rot1 L u2)))) := by
    have hexp : dot L p1 p2 =
        49 * dot L v1 v2 + 126 * dot L v1 (rot1 L v2) + 81 * dot L v1 (rot1 L (rot1 L v2)) := by
      simp only [p1, p2]
      rw [dot_add_left, dot_add_right, dot_add_right,
          dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
          dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
          ← dot_rot1_right L hL1 v1 v2, dot_rotM1_rot1 L hL1 v1 v2]
      omega
    rw [hexp, Int.mul_add, Int.mul_add,
        int_mul_swap12 (4 * D_L L) 49, int_mul_swap12 (4 * D_L L) 126, int_mul_swap12 (4 * D_L L) 81,
        dot_four_D_v2 L hL1 v1 v2, dot_four_D_rot1_v2 L hL1 v1 v2, dot_four_D_rot2_v2 L hL1 v1 v2]
  have h_d1_t2 : dot L d1 t2 =
      -196 * dot L v1 u2 + 635 * dot L v1 (rot1 L u2) -
      682 * dot L v1 (rot1 L (rot1 L u2)) + 243 * dot L v1 (rot1 L (rot1 L (rot1 L u2))) := by
    have hdu1 : rot1 L du2 = fun i => rot1 L u2 i - rot1 L (rot1 L u2) i := rfl
    have hdu2 : rot1 L (rot1 L du2) = fun i => rot1 L (rot1 L u2) i - rot1 L (rot1 L (rot1 L u2)) i := rfl
    simp only [d1, t2]
    rw [hdu2, hdu1, dot_sub_left, dot_sub_right, dot_sub_right,
        dot_scale_right, dot_scale_right, dot_scale_right, dot_scale_right,
        dot_sub_right, dot_sub_right, dot_sub_right, dot_sub_right,
        dot_rot1_rot1 L hL1 v1 u2, dot_rot1_rot2 L hL1 v1 u2, dot_rot1_rot3 L hL1 v1 u2]
    omega
  have h_lhs : 2016 * D_L L * (124 * D_L L * dot L v1 (rot1 L v2) + dot L v1 (rot1 L (rot1 L u2))) =
      D_L L * (62496 * (4 * D_L L * dot L v1 (rot1 L v2)) + 2016 * dot L v1 (rot1 L (rot1 L u2))) := by
    rw [Int.mul_add, Int.mul_add, int_mul_D2_a 2016 124 (D_L L), int_mul_D2_e 62496 4 (D_L L),
        Int.mul_comm 2016 (D_L L), Int.mul_assoc (D_L L) 2016]
    rfl
  have h_rhs1 : 1008 * D_L L * D_L L * dot L p1 p2 =
      D_L L * (252 * (4 * D_L L * dot L p1 p2)) := by
    rw [int_mul_D2_e 252 4 (D_L L), Int.mul_assoc 1008 (D_L L) (D_L L),
        Int.mul_assoc 1008 (D_L L * D_L L)]
    rfl
  have h_rhs2 : 252 * D_L L * dot L d1 t2 = D_L L * (252 * dot L d1 t2) := by
    rw [Int.mul_comm 252 (D_L L), Int.mul_assoc]
  rw [h_lhs, h_rhs1, h_rhs2, ← Int.mul_add]
  congr 1
  rw [dot_four_D_rot1_v2 L hL1 v1 v2, h_p1_p2, h_d1_t2]
  dsimp only [u2]
  omega

/-- Block `(2, 2)` pure-integer polynomial identity via `u2 = qOp L v2`. -/
theorem sos_block_22_identity (L : Nat) (hL : L ≥ 3) (v2 : Nat → Int) :
    let u2 := qOp L v2
    let p2 := fun i => 7 * v2 i + 9 * rot1 L v2 i
    let du2 := fun i => u2 i - rot1 L u2 i
    let t2 := fun i => 196 * rot1 L du2 i - 243 * rot1 L (rot1 L du2) i
    2016 * D_L L * (128 * D_L L * normSq L v2) =
    1008 * D_L L * D_L L * normSq L p2 + normSq L t2 + 1760 * normSq L du2 := by
  intro u2 p2 du2 t2
  have hL1 : L ≥ 1 := by omega
  have h_sq4D : (4 * D_L L) * (4 * D_L L) = 16 * (D_L L * D_L L) := by
    have h := int_mul_D2_a 4 4 (D_L L) 1
    simp only [Int.mul_one] at h
    exact h
  have h_norm_v2 : 16 * (D_L L * D_L L * normSq L v2) =
      25 * normSq L u2 - 24 * dot L u2 (rot1 L u2) := by
    have h1 : normSq L (fun i => 4 * D_L L * v2 i) = normSq L (fun i => 4 * u2 i - 3 * rot1 L u2 i) := by
      unfold normSq dot
      apply sumNat_congr; intro i hi
      dsimp only
      have h := four_minus_three_rot1_qOp L hL1 v2 i hi
      rw [← h]
    rw [normSq_scale, h_sq4D, Int.mul_assoc 16 (D_L L * D_L L),
        normSq_sub, normSq_scale, normSq_scale,
        dot_scale_left, dot_scale_right, normSq_rot1 L hL1] at h1
    omega
  have h_dot_v2 : 16 * (D_L L * D_L L * dot L v2 (rot1 L v2)) =
      25 * dot L u2 (rot1 L u2) - 12 * normSq L u2 - 12 * dot L u2 (rot1 L (rot1 L u2)) := by
    have h1 : dot L (fun i => 4 * D_L L * v2 i) (fun i => 4 * D_L L * rot1 L v2 i) =
              dot L (fun i => 4 * u2 i - 3 * rot1 L u2 i)
                    (fun i => 4 * rot1 L u2 i - 3 * rot1 L (rot1 L u2) i) := by
      unfold dot
      apply sumNat_congr; intro i hi
      dsimp only
      have ha := four_minus_three_rot1_qOp L hL1 v2 i hi
      have hb : 4 * D_L L * rot1 L v2 i = 4 * rot1 L u2 i - 3 * rot1 L (rot1 L u2) i := by
        unfold rot1
        have hlt : (i + L - 1) % L < L := Nat.mod_lt _ (by omega)
        exact (four_minus_three_rot1_qOp L hL1 v2 ((i + L - 1) % L) hlt).symm
      rw [← ha, hb]
    rw [dot_scale_left, dot_scale_right, ← Int.mul_assoc, h_sq4D, Int.mul_assoc 16 (D_L L * D_L L),
        dot_sub_left, dot_sub_right, dot_sub_right,
        dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
        dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
        dot_rot1_rot1 L hL1 u2 u2, dot_rot1_rot2 L hL1 u2 u2] at h1
    unfold normSq; omega
  have h_p2 : normSq L p2 = 130 * normSq L v2 + 126 * dot L v2 (rot1 L v2) := by
    simp only [p2]
    rw [normSq_add, normSq_scale, normSq_scale, dot_scale_left, dot_scale_right, normSq_rot1 L hL1]
    omega
  have h_du2 : normSq L du2 = 2 * normSq L u2 - 2 * dot L u2 (rot1 L u2) := by
    simp only [du2]; rw [normSq_sub, normSq_rot1 L hL1]; omega
  have h_du2_rot : dot L du2 (rot1 L du2) =
      -normSq L u2 + 2 * dot L u2 (rot1 L u2) - dot L u2 (rot1 L (rot1 L u2)) := by
    have hdu1 : rot1 L du2 = fun i => rot1 L u2 i - rot1 L (rot1 L u2) i := rfl
    simp only [du2]
    rw [hdu1, dot_sub_left, dot_sub_right, dot_sub_right,
        dot_rot1_rot1 L hL1 u2 u2, dot_rot1_rot2 L hL1 u2 u2]
    unfold normSq; omega
  have h_t2 : normSq L t2 = 97465 * normSq L du2 - 95256 * dot L du2 (rot1 L du2) := by
    simp only [t2]
    rw [normSq_sub, normSq_scale, normSq_scale, dot_scale_left, dot_scale_right,
        normSq_rot1 L hL1, normSq_rot1 L hL1, normSq_rot1 L hL1, dot_rot1_rot2 L hL1 du2 du2]
    omega
  have h_lhs : 2016 * D_L L * (128 * D_L L * normSq L v2) =
      16128 * (16 * (D_L L * D_L L * normSq L v2)) := by
    rw [int_mul_D2_a 2016 128 (D_L L), int_mul_3l 16128 16]; rfl
  have h_rhs1 : 1008 * D_L L * D_L L * normSq L p2 =
      8190 * (16 * (D_L L * D_L L * normSq L v2)) + 7938 * (16 * (D_L L * D_L L * dot L v2 (rot1 L v2))) := by
    rw [h_p2, Int.mul_add, int_mul_D2_b 1008 130 (D_L L), int_mul_D2_b 1008 126 (D_L L),
        int_mul_3l 8190 16, int_mul_3l 7938 16]
    rfl
  rw [h_lhs, h_rhs1, h_norm_v2, h_dot_v2, h_t2, h_du2, h_du2_rot]
  omega

/-- **MASTER UNIVERSAL 3-TERM GROUP-RING SUM-OF-SQUARES IDENTITY (ALL `L >= 3`):**
    `2016 * D_L * (v^T X_tilde^(L) v) = 1008 * D_L^2 * ||w1||^2 + ||w2||^2 + 1760 * ||w3||^2`. -/
theorem bandeira103_all_L_psd_sos_identity (L : Nat) (hL : L ≥ 3) (v0 v1 v2 : Nat → Int) :
    2016 * D_L L * quadForm L v0 v1 v2 =
    1008 * D_L L * D_L L * normSq L (sosW1 L v0 v1 v2) +
    normSq L (sosW2 L v1 v2) +
    1760 * normSq L (sosW3 L v2) := by
  have hL1 : L ≥ 1 := by omega
  let p1 := fun i => 7 * v1 i + 9 * rotM1 L v1 i
  let p2 := fun i => 7 * v2 i + 9 * rot1 L v2 i
  let d1 := fun i => v1 i - rot1 L v1 i
  let u2 := qOp L v2
  let du2 := fun i => u2 i - rot1 L u2 i
  let t2 := fun i => 196 * rot1 L du2 i - 243 * rot1 L (rot1 L du2) i
  have hw1 : normSq L (sosW1 L v0 v1 v2) =
      256 * normSq L v0 + normSq L p1 + normSq L p2 +
      32 * dot L v0 p1 + 32 * dot L v0 p2 + 2 * dot L p1 p2 := by
    have heq : sosW1 L v0 v1 v2 = fun i => (16 * v0 i + p1 i) + p2 i := rfl
    rw [heq, normSq_add, normSq_add, normSq_scale,
        dot_add_left, dot_scale_left, dot_scale_left]
    omega
  have hw2 : normSq L (sosW2 L v1 v2) =
      63504 * D_L L * D_L L * normSq L d1 + 504 * D_L L * dot L d1 t2 + normSq L t2 := by
    have heq : sosW2 L v1 v2 = fun i => (252 * D_L L) * d1 i + t2 i := by
      funext i; simp only [sosW2, d1, u2, du2, t2]
    rw [heq, normSq_add, normSq_scale, dot_scale_left]
    have h252 : (252 * D_L L) * (252 * D_L L) * normSq L d1 = 63504 * D_L L * D_L L * normSq L d1 := by
      rw [Int.mul_assoc (252 * D_L L) (252 * D_L L), int_mul_D2_a 252 252 (D_L L) (normSq L d1),
          Int.mul_assoc 63504 (D_L L) (D_L L), Int.mul_assoc 63504 (D_L L * D_L L)]
      rfl
    have h504 : 2 * (252 * D_L L * dot L d1 t2) = 504 * D_L L * dot L d1 t2 := by
      rw [← Int.mul_assoc 2 (252 * D_L L), ← Int.mul_assoc 2 252]; rfl
    rw [h252, h504]
  have hp1 : normSq L p1 = 130 * normSq L v1 + 126 * dot L v1 (rot1 L v1) := by
    simp only [p1]
    rw [normSq_add, normSq_scale, normSq_scale, dot_scale_left, dot_scale_right,
        normSq_rotM1 L hL1, dot_u_rot1_eq_dot_u_rotM1 L hL1]
    omega
  have hd1 : normSq L d1 = 2 * normSq L v1 - 2 * dot L v1 (rot1 L v1) := by
    simp only [d1]; rw [normSq_sub, normSq_rot1 L hL1]; omega
  have hblk00 : 1008 * D_L L * D_L L * (256 * normSq L v0) =
      2016 * D_L L * (128 * D_L L * normSq L v0) := by
    rw [int_mul_D2_b 1008 256 (D_L L), int_mul_D2_a 2016 128 (D_L L)]; rfl
  have hblk11 : 1008 * D_L L * D_L L * normSq L p1 + 63504 * D_L L * D_L L * normSq L d1 =
      2016 * D_L L * (128 * D_L L * normSq L v1) := by
    rw [hp1, hd1, Int.mul_add, Int.mul_sub,
        int_mul_D2_b 1008 130 (D_L L), int_mul_D2_b 1008 126 (D_L L),
        int_mul_D2_b 63504 2 (D_L L), int_mul_D2_b 63504 2 (D_L L),
        int_mul_D2_a 2016 128 (D_L L)]
    omega
  have hblk01 : 1008 * D_L L * D_L L * (32 * dot L v0 p1) =
      2016 * D_L L * (2 * (56 * D_L L * dot L v0 v1 + 72 * D_L L * dot L v0 (rotM1 L v1))) := by
    have hdot : dot L v0 p1 = 7 * dot L v0 v1 + 9 * dot L v0 (rotM1 L v1) := by
      simp only [p1]; rw [dot_add_right, dot_scale_right, dot_scale_right]
    rw [hdot, Int.mul_add 32, Int.mul_add (1008 * D_L L * D_L L),
        Int.mul_add 2, Int.mul_add (2016 * D_L L),
        int_mul_3l 32 7, int_mul_3l 32 9,
        int_mul_D2_b 1008 (32 * 7) (D_L L), int_mul_D2_b 1008 (32 * 9) (D_L L),
        int_mul_D2_c 2016 2 56 (D_L L), int_mul_D2_c 2016 2 72 (D_L L)]
    rfl
  have hblk02 : 1008 * D_L L * D_L L * (32 * dot L v0 p2) =
      2016 * D_L L * (2 * (56 * D_L L * dot L v0 v2 + 72 * D_L L * dot L v0 (rot1 L v2))) := by
    have hdot : dot L v0 p2 = 7 * dot L v0 v2 + 9 * dot L v0 (rot1 L v2) := by
      simp only [p2]; rw [dot_add_right, dot_scale_right, dot_scale_right]
    rw [hdot, Int.mul_add 32, Int.mul_add (1008 * D_L L * D_L L),
        Int.mul_add 2, Int.mul_add (2016 * D_L L),
        int_mul_3l 32 7, int_mul_3l 32 9,
        int_mul_D2_b 1008 (32 * 7) (D_L L), int_mul_D2_b 1008 (32 * 9) (D_L L),
        int_mul_D2_c 2016 2 56 (D_L L), int_mul_D2_c 2016 2 72 (D_L L)]
    rfl
  have hblk12 := sos_block_12_identity L hL v1 v2
  have hblk22 := sos_block_22_identity L hL v2
  have hblk12_2 : 1008 * D_L L * D_L L * (2 * dot L p1 p2) + 504 * D_L L * dot L d1 t2 =
      2016 * D_L L * (2 * (124 * D_L L * dot L v1 (rot1 L v2) + dot L v1 (rot1 L (rot1 L u2)))) := by
    rw [int_mul_swap12 (1008 * D_L L * D_L L) 2,
        int_mul_swap12 (2016 * D_L L) 2]
    have hB : 504 * D_L L * dot L d1 t2 = 2 * (252 * D_L L * dot L d1 t2) := by
      have : (504 : Int) = 2 * 252 := by decide
      rw [this, Int.mul_assoc 2 252, Int.mul_assoc 2 (252 * D_L L)]
    rw [hB, ← Int.mul_add, ← hblk12]
  unfold quadForm
  rw [blockForm_diag L 0 hL, blockForm_diag L 1 hL, blockForm_diag L 2 hL,
      blockForm_01 L hL, blockForm_02 L hL, blockForm_12 L hL, hw1, hw2]
  have hw3 : sosW3 L v2 = du2 := rfl
  rw [hw3]
  -- Distribute ONLY the outer multiplications on LHS and RHS
  rw [Int.mul_add (2016 * D_L L), Int.mul_add (2016 * D_L L), Int.mul_add (2016 * D_L L),
      Int.mul_add (2016 * D_L L), Int.mul_add (2016 * D_L L),
      Int.mul_add (1008 * D_L L * D_L L), Int.mul_add (1008 * D_L L * D_L L),
      Int.mul_add (1008 * D_L L * D_L L), Int.mul_add (1008 * D_L L * D_L L),
      Int.mul_add (1008 * D_L L * D_L L)]
  rw [← hblk00, ← hblk01, ← hblk02, ← hblk11, ← hblk12_2, hblk22]
  dsimp only [p1, p2, d1, u2, du2, t2]
  omega

/-- (5) **UNIVERSAL POSITIVE SEMIDEFINITENESS OVER INTEGER VECTORS FOR ALL `L >= 3`:**
    `0 <= v^T X_tilde^(L) v` for EVERY `L >= 3` and EVERY integer test vector `v0, v1, v2 : Nat -> Int`.
    (Extension from `Z^(3L)` to `Q^(3L)` by homogeneity and to `R^(3L)` by continuity is a standard
    one-line prose argument and is not formalized in Lean.) -/
theorem bandeira103_all_L_psd (L : Nat) (hL : L ≥ 3) (v0 v1 v2 : Nat → Int) :
    0 ≤ quadForm L v0 v1 v2 := by
  have hsos := bandeira103_all_L_psd_sos_identity L hL v0 v1 v2
  have hD : 0 < D_L L := D_L_pos L (by omega)
  have h1 : 0 ≤ 1008 * D_L L * D_L L * normSq L (sosW1 L v0 v1 v2) := by
    have hcoeff : 0 ≤ 1008 * D_L L * D_L L :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hD)) (Int.le_of_lt hD)
    exact Int.mul_nonneg hcoeff (normSq_nonneg L _)
  have h2 : 0 ≤ normSq L (sosW2 L v1 v2) := normSq_nonneg L _
  have h3 : 0 ≤ 1760 * normSq L (sosW3 L v2) := Int.mul_nonneg (by decide) (normSq_nonneg L _)
  have hprod : 0 ≤ 2016 * D_L L * quadForm L v0 v1 v2 := by omega
  have hpos : 0 < 2016 * D_L L := by omega
  rcases Int.le_total 0 (quadForm L v0 v1 v2) with hq | hq
  · exact hq
  · by_cases hq0 : quadForm L v0 v1 v2 = 0
    · rw [hq0]; exact Int.le_refl 0
    · have hpos_neg : 0 < -quadForm L v0 v1 v2 := by omega
      have hm := Int.mul_pos hpos hpos_neg
      rw [Int.mul_neg] at hm
      omega

/-! ### Section 6: Universal All-`L >= 3` Integer Instance `Y^(L)`, Exact `OPT_int = 657`, and Strict SDP Gap -/

def y0 (i : Nat) : Int := if i = 0 then 15 else 0
def y1 (i : Nat) : Int := (if i = 0 then 4 else 0) + (if i = 1 then 5 else 0)
def y2 (L i : Nat) : Int := (if i = 0 then 4 else 0) + (if i = L - 1 then 5 else 0)

def intObj (L s0 s1 s2 : Nat) : Int :=
  let a0 := shiftPow L (negMod L s0) y0
  let a1 := shiftPow L (negMod L s1) y1
  let a2 := shiftPow L (negMod L s2) (y2 L)
  normSq L (fun i => a0 i + a1 i + a2 i)

def basis (p i : Nat) : Int := if i = p then 1 else 0

theorem dot_basis_basis (L p q : Nat) (hp : p < L) :
    dot L (basis p) (basis q) = if p = q then 1 else 0 := by
  unfold dot basis
  have h : sumNat L (fun i => (if i = p then (1 : Int) else 0) * (if i = q then 1 else 0)) =
           sumNat L (fun i => if i = p then (if p = q then (1 : Int) else 0) else 0) := by
    apply sumNat_congr; intro i _
    by_cases hip : i = p
    · rw [hip]; by_cases hpq : p = q <;> simp [hpq]
    · simp [hip]
  rw [h, sumNat_single L p _ hp]

theorem shiftPow_basis (L : Nat) (hL : L ≥ 1) (s p i : Nat) (hp : p < L) (hi : i < L) :
    shiftPow L s (basis p) i = basis ((p + s) % L) i := by
  rw [shiftPow_eval L hL s (basis p) i hi]
  unfold basis
  have hiff : (i + L - s % L) % L = p ↔ i = (p + s) % L := by
    have hs : s % L < L := Nat.mod_lt s (by omega)
    have hps : (p + s) % L = (p + s % L) % L := by
      rw [Nat.add_mod p s L, Nat.mod_eq_of_lt hp, Nat.add_mod p (s % L) L,
          Nat.mod_eq_of_lt hp, Nat.mod_mod]
    rw [hps]
    constructor
    · intro h
      have hadd : ((i + L - s % L) % L + s % L) % L = (p + s % L) % L := by rw [h]
      have hleft : ((i + L - s % L) % L + s % L) % L = i := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt hs]
        have hback : (i + L - s % L + s % L) % L = ((i + L - s % L) % L + s % L % L) % L :=
          Nat.add_mod _ _ L
        rw [Nat.mod_eq_of_lt hs] at hback
        rw [← hback]
        have heq : i + L - s % L + s % L = i + L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [hleft] at hadd; exact hadd
    · intro h
      rw [h]
      by_cases hlt : p + s % L < L
      · rw [Nat.mod_eq_of_lt hlt]
        have : p + s % L + L - s % L = p + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · have hlt2 : p + s % L - L < L := by omega
        have hmod : (p + s % L) % L = p + s % L - L := by
          have hsplit : p + s % L = (p + s % L - L) + L := by omega
          conv => lhs; rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have : p + s % L - L + L - s % L = p := by omega
        rw [this, Nat.mod_eq_of_lt hp]
  by_cases hcond : (i + L - s % L) % L = p
  · have hr := hiff.mp hcond
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true hr)]
  · have hr : ¬(i = (p + s) % L) := fun hc => hcond (hiff.mpr hc)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), ite_eq_right_of_eq_false _ _ (eq_false hr)]

theorem y0_eq_basis : y0 = fun j => 15 * basis 0 j := by
  funext j; unfold y0 basis; split <;> simp

theorem y1_eq_basis : y1 = fun j => 4 * basis 0 j + 5 * basis 1 j := by
  funext j; unfold y1 basis; split <;> split <;> simp

theorem y2_eq_basis (L : Nat) : y2 L = fun j => 4 * basis 0 j + 5 * basis (L - 1) j := by
  funext j; unfold y2 basis; split <;> split <;> simp

theorem dot_y0_shift_y1 (L : Nat) (hL : L ≥ 3) (s : Nat) (hs : s < L) :
    dot L y0 (shiftPow L s y1) =
    (if s = 0 then 60 else 0) + (if s = L - 1 then 75 else 0) := by
  have h1 : ∀ i, i < L → shiftPow L s y1 i =
      4 * basis (s % L) i + 5 * basis ((1 + s) % L) i := by
    intro i hi
    rw [y1_eq_basis, shiftPow_add_vec, shiftPow_scale, shiftPow_scale]
    dsimp only
    rw [shiftPow_basis L (by omega) s 0 i (by omega) hi,
        shiftPow_basis L (by omega) s 1 i (by omega) hi, Nat.zero_add]
  rw [dot_congr_right h1, y0_eq_basis, dot_add_right, dot_scale_left, dot_scale_right,
      dot_scale_left, dot_scale_right,
      dot_basis_basis L 0 (s % L) (by omega), dot_basis_basis L 0 ((1 + s) % L) (by omega),
      Nat.mod_eq_of_lt hs]
  have h1s : (0 = (1 + s) % L) ↔ s = L - 1 := by
    constructor
    · intro h
      by_cases hsl : s = L - 1
      · exact hsl
      · have hlt : 1 + s < L := by omega
        rw [Nat.mod_eq_of_lt hlt] at h; omega
    · intro h; subst h
      have hadd : 1 + (L - 1) = L := by omega
      rw [hadd, Nat.mod_self]
  by_cases hs0 : s = 0
  · have hn : ¬(0 = (1 + s) % L) := fun hc => by have := h1s.mp hc; omega
    have hnp : s ≠ L - 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs0.symm), ite_eq_right_of_eq_false _ _ (eq_false hn),
        ite_eq_left_of_eq_true _ _ (eq_true hs0), ite_eq_right_of_eq_false _ _ (eq_false hnp)]
    decide
  · have hne0 : ¬(0 = s) := fun hc => hs0 hc.symm
    by_cases hsp : s = L - 1
    · have hp : 0 = (1 + s) % L := h1s.mpr hsp
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_left_of_eq_true _ _ (eq_true hp),
          ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_left_of_eq_true _ _ (eq_true hsp)]
      decide
    · have hnp : ¬(0 = (1 + s) % L) := fun hc => hsp (h1s.mp hc)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_right_of_eq_false _ _ (eq_false hnp),
          ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false hsp)]
      decide

theorem dot_y0_shift_y2 (L : Nat) (hL : L ≥ 3) (s : Nat) (hs : s < L) :
    dot L y0 (shiftPow L s (y2 L)) =
    (if s = 0 then 60 else 0) + (if s = 1 then 75 else 0) := by
  have h2 : ∀ i, i < L → shiftPow L s (y2 L) i =
      4 * basis (s % L) i + 5 * basis ((L - 1 + s) % L) i := by
    intro i hi
    rw [y2_eq_basis L, shiftPow_add_vec, shiftPow_scale, shiftPow_scale]
    dsimp only
    rw [shiftPow_basis L (by omega) s 0 i (by omega) hi,
        shiftPow_basis L (by omega) s (L - 1) i (by omega) hi, Nat.zero_add]
  rw [dot_congr_right h2, y0_eq_basis, dot_add_right, dot_scale_left, dot_scale_right,
      dot_scale_left, dot_scale_right,
      dot_basis_basis L 0 (s % L) (by omega), dot_basis_basis L 0 ((L - 1 + s) % L) (by omega),
      Nat.mod_eq_of_lt hs]
  have hls : (0 = (L - 1 + s) % L) ↔ s = 1 := by
    constructor
    · intro h
      by_cases hs0 : s = 0
      · subst hs0; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h; omega
      · have hmod : (L - 1 + s) % L = s - 1 := by
          have : L - 1 + s = (s - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; omega
    · intro h; subst h
      have hadd : L - 1 + 1 = L := by omega
      rw [hadd, Nat.mod_self]
  by_cases hs0 : s = 0
  · have hn : ¬(0 = (L - 1 + s) % L) := fun hc => by have := hls.mp hc; omega
    have hn1 : s ≠ 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs0.symm), ite_eq_right_of_eq_false _ _ (eq_false hn),
        ite_eq_left_of_eq_true _ _ (eq_true hs0), ite_eq_right_of_eq_false _ _ (eq_false hn1)]
    decide
  · have hne0 : ¬(0 = s) := fun hc => hs0 hc.symm
    by_cases hs1 : s = 1
    · have hp : 0 = (L - 1 + s) % L := hls.mpr hs1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_left_of_eq_true _ _ (eq_true hp),
          ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_left_of_eq_true _ _ (eq_true hs1)]
      decide
    · have hn1 : ¬(0 = (L - 1 + s) % L) := fun hc => hs1 (hls.mp hc)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_eq_right_of_eq_false _ _ (eq_false hn1),
          ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false hs1)]
      decide

theorem dot_y1_shift_y2 (L : Nat) (hL : L ≥ 3) (s : Nat) (hs : s < L) :
    dot L y1 (shiftPow L s (y2 L)) =
    (if s = 0 then 16 else 0) + (if s = 1 then 40 else 0) + (if s = 2 then 25 else 0) := by
  have h2 : ∀ i, i < L → shiftPow L s (y2 L) i =
      4 * basis s i + 5 * basis ((L - 1 + s) % L) i := by
    intro i hi
    rw [y2_eq_basis L, shiftPow_add_vec, shiftPow_scale, shiftPow_scale]
    dsimp only
    rw [shiftPow_basis L (by omega) s 0 i (by omega) hi,
        shiftPow_basis L (by omega) s (L - 1) i (by omega) hi,
        Nat.zero_add, Nat.mod_eq_of_lt hs]
  rw [dot_congr_right h2, y1_eq_basis, dot_add_left, dot_add_right, dot_add_right,
      dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
      dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
      dot_basis_basis L 0 s (by omega), dot_basis_basis L 0 ((L - 1 + s) % L) (by omega),
      dot_basis_basis L 1 s (by omega), dot_basis_basis L 1 ((L - 1 + s) % L) (by omega)]
  have h0s : (0 = (L - 1 + s) % L) ↔ s = 1 := by
    constructor
    · intro h
      by_cases hs0 : s = 0
      · subst hs0; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h; omega
      · have hmod : (L - 1 + s) % L = s - 1 := by
          have : L - 1 + s = (s - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; omega
    · intro h; subst h
      have hadd : L - 1 + 1 = L := by omega
      rw [hadd, Nat.mod_self]
  have h1s : (1 = (L - 1 + s) % L) ↔ s = 2 := by
    constructor
    · intro h
      by_cases hs0 : s = 0
      · subst hs0; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h; omega
      · have hmod : (L - 1 + s) % L = s - 1 := by
          have : L - 1 + s = (s - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; omega
    · intro h; subst h
      have hadd : L - 1 + 2 = 1 + L := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases hs0 : s = 0
  · subst hs0
    have h0n : ¬(0 = (L - 1 + 0) % L) := fun hc => by have := h0s.mp hc; omega
    have h1n : ¬(1 = (L - 1 + 0) % L) := fun hc => by have := h1s.mp hc; omega
    simp only [h0n, h1n, ↓reduceIte]
    decide
  · by_cases hs1 : s = 1
    · subst hs1
      have h0p : 0 = (L - 1 + 1) % L := h0s.mpr rfl
      have h1n : ¬(1 = (L - 1 + 1) % L) := fun hc => by have := h1s.mp hc; omega
      simp only [← h0p, ↓reduceIte]; decide
    · by_cases hs2 : s = 2
      · subst hs2
        have h0n : ¬(0 = (L - 1 + 2) % L) := fun hc => by have := h0s.mp hc; omega
        have h1p : 1 = (L - 1 + 2) % L := h1s.mpr rfl
        simp only [← h1p, ↓reduceIte]; decide
      · have h0n : ¬(0 = (L - 1 + s) % L) := fun hc => hs1 (h0s.mp hc)
        have h1n : ¬(1 = (L - 1 + s) % L) := fun hc => hs2 (h1s.mp hc)
        have ha : ¬(0 = s) := fun hc => hs0 hc.symm
        have hb : ¬(1 = s) := fun hc => hs1 hc.symm
        simp only [hs0, hs1, hs2, h0n, h1n, ha, hb, ↓reduceIte]
        decide

theorem normSq_y0 (L : Nat) (hL : L ≥ 3) : normSq L y0 = 225 := by
  rw [y0_eq_basis, normSq_scale]; unfold normSq
  rw [dot_basis_basis L 0 0 (by omega)]; decide

theorem normSq_y1 (L : Nat) (hL : L ≥ 3) : normSq L y1 = 41 := by
  rw [y1_eq_basis, normSq_add, normSq_scale, normSq_scale, dot_scale_left, dot_scale_right]
  unfold normSq
  rw [dot_basis_basis L 0 0 (by omega), dot_basis_basis L 1 1 (by omega),
      dot_basis_basis L 0 1 (by omega)]
  decide

theorem normSq_y2 (L : Nat) (hL : L ≥ 3) : normSq L (y2 L) = 41 := by
  rw [y2_eq_basis L, normSq_add, normSq_scale, normSq_scale, dot_scale_left, dot_scale_right]
  unfold normSq
  have hne : ¬(0 = L - 1) := by omega
  rw [dot_basis_basis L 0 0 (by omega), dot_basis_basis L (L - 1) (L - 1) (by omega),
      dot_basis_basis L 0 (L - 1) (by omega)]
  simp [hne]

theorem add_negMod_self (L a : Nat) (hL : L ≥ 1) : (a + negMod L a) % L = 0 := by
  unfold negMod
  rw [Nat.add_mod a ((L - a % L) % L) L, Nat.mod_mod]
  by_cases ha0 : a % L = 0
  · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  · have hlt : L - a % L < L := by omega
    have hmod_lt : a % L < L := Nat.mod_lt a (by omega)
    rw [Nat.mod_eq_of_lt hlt]
    have : a % L + (L - a % L) = L := by omega
    rw [this, Nat.mod_self]

theorem dot_shiftPow_shiftPow (L : Nat) (hL : L ≥ 1) (a b : Nat) (u v : Nat → Int) :
    dot L (shiftPow L a u) (shiftPow L b v) = dot L u (shiftPow L ((b + negMod L a) % L) v) := by
  have ha_step : ∀ k (w1 w2 : Nat → Int), dot L (shiftPow L k w1) (shiftPow L k w2) = dot L w1 w2 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ih => intro w1 w2; simp only [shiftPow]; rw [dot_rot1_rot1 L hL, ih]
  have hcancel : ∀ i, i < L → shiftPow L (a + negMod L a) u i = u i := by
    intro i hi
    rw [shiftPow_eval L hL _ u i hi, add_negMod_self L a hL,
        Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [← ha_step (negMod L a) (shiftPow L a u) (shiftPow L b v),
      ← shiftPow_add L (negMod L a) a u, ← shiftPow_add L (negMod L a) b v,
      Nat.add_comm (negMod L a) a, Nat.add_comm (negMod L a) b,
      dot_congr_left hcancel]
  apply dot_congr_right; intro i hi
  rw [shiftPow_eval L hL (b + negMod L a) v i hi,
      shiftPow_eval L hL ((b + negMod L a) % L) v i hi, Nat.mod_mod]

/-- **EXACT INTEGER UPPER BOUND FOR ALL `L >= 3` AND ALL SHIFT TRIPLES `(s0, s1, s2)`:** -/
theorem bandeira103_all_L_int_upper_bound (L : Nat) (hL : L ≥ 3) (s0 s1 s2 : Nat) :
    intObj L s0 s1 s2 ≤ 657 := by
  have hL1 : L ≥ 1 := by omega
  unfold intObj
  let t0 := negMod L s0
  let t1 := negMod L s1
  let t2 := negMod L s2
  let a0 := shiftPow L t0 y0
  let a1 := shiftPow L t1 y1
  let a2 := shiftPow L t2 (y2 L)
  have hexp : normSq L (fun i => a0 i + a1 i + a2 i) =
      normSq L a0 + normSq L a1 + normSq L a2 +
      2 * dot L a0 a1 + 2 * dot L a0 a2 + 2 * dot L a1 a2 := by
    rw [normSq_add, normSq_add, dot_add_left]; omega
  rw [hexp]
  have hn0 : normSq L a0 = 225 := by
    unfold normSq a0; rw [dot_shiftPow_shiftPow L hL1, add_negMod_self L t0 hL1]; exact normSq_y0 L hL
  have hn1 : normSq L a1 = 41 := by
    unfold normSq a1; rw [dot_shiftPow_shiftPow L hL1, add_negMod_self L t1 hL1]; exact normSq_y1 L hL
  have hn2 : normSq L a2 = 41 := by
    unfold normSq a2; rw [dot_shiftPow_shiftPow L hL1, add_negMod_self L t2 hL1]; exact normSq_y2 L hL
  let d1 := (t1 + negMod L t0) % L
  let d2 := (t2 + negMod L t0) % L
  let d12 := (t2 + negMod L t1) % L
  have hd1_lt : d1 < L := Nat.mod_lt _ (by omega)
  have hd2_lt : d2 < L := Nat.mod_lt _ (by omega)
  have hd12_lt : d12 < L := Nat.mod_lt _ (by omega)
  have h01 : dot L a0 a1 = (if d1 = 0 then 60 else 0) + (if d1 = L - 1 then 75 else 0) := by
    unfold a0 a1; rw [dot_shiftPow_shiftPow L hL1]; exact dot_y0_shift_y1 L hL d1 hd1_lt
  have h02 : dot L a0 a2 = (if d2 = 0 then 60 else 0) + (if d2 = 1 then 75 else 0) := by
    unfold a0 a2; rw [dot_shiftPow_shiftPow L hL1]; exact dot_y0_shift_y2 L hL d2 hd2_lt
  have h12 : dot L a1 a2 = (if d12 = 0 then 16 else 0) + (if d12 = 1 then 40 else 0) + (if d12 = 2 then 25 else 0) := by
    unfold a1 a2; rw [dot_shiftPow_shiftPow L hL1]; exact dot_y1_shift_y2 L hL d12 hd12_lt
  have hcocycle : (d1 + d12) % L = d2 := by
    simp only [d1, d2, d12]
    rw [Nat.add_mod ((t1 + negMod L t0) % L) ((t2 + negMod L t1) % L) L,
        Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hrearr : t1 + negMod L t0 + (t2 + negMod L t1) = (t2 + negMod L t0) + (t1 + negMod L t1) := by omega
    rw [hrearr, Nat.add_mod, add_negMod_self L t1 hL1, Nat.add_zero, Nat.mod_mod]
  rw [hn0, hn1, hn2, h01, h02, h12]
  by_cases h1_0 : d1 = 0
  · by_cases h2_0 : d2 = 0
    · have h12_val : d12 = 0 := by
        rw [h1_0, h2_0, Nat.zero_add, Nat.mod_eq_of_lt hd12_lt] at hcocycle; exact hcocycle
      simp [h1_0, h2_0, h12_val]; omega
    · by_cases h2_1 : d2 = 1
      · have h12_val : d12 = 1 := by
          rw [h1_0, h2_1, Nat.zero_add, Nat.mod_eq_of_lt hd12_lt] at hcocycle; exact hcocycle
        simp [h1_0, h2_1, h12_val]; omega
      · simp [h1_0, h2_0, h2_1]; split <;> split <;> split <;> omega
  · by_cases h1_p : d1 = L - 1
    · by_cases h2_0 : d2 = 0
      · have h12_val : d12 = 1 := by
          rw [h1_p, h2_0] at hcocycle
          by_cases hc : d12 = 0
          · rw [hc, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hcocycle; omega
          · have hmod : (L - 1 + d12) % L = d12 - 1 := by
              have : L - 1 + d12 = (d12 - 1) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hcocycle; omega
        simp [h1_p, h2_0, h12_val]; omega
      · by_cases h2_1 : d2 = 1
        · have h12_val : d12 = 2 := by
            rw [h1_p, h2_1] at hcocycle
            by_cases hc : d12 = 0
            · rw [hc, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hcocycle; omega
            · have hmod : (L - 1 + d12) % L = d12 - 1 := by
                have : L - 1 + d12 = (d12 - 1) + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at hcocycle; omega
          simp [h1_p, h2_1, h12_val]; omega
        · simp [h1_p, h2_0, h2_1]; split <;> split <;> split <;> omega
    · simp [h1_0, h1_p]
      split <;> split <;> split <;> split <;> split <;> omega

/-- Attainment of `OPT_int(Y^(L)) = 657` at `(s0, s1, s2) = (0, 1, L - 1)` for every `L >= 3`. -/
theorem bandeira103_all_L_int_attained (L : Nat) (hL : L ≥ 3) :
    intObj L 0 1 (L - 1) = 657 := by
  have hL1 : L ≥ 1 := by omega
  unfold intObj
  have hn0 : negMod L 0 = 0 := negMod_zero L
  have hn1 : negMod L 1 = L - 1 := (negMod_eq_pred_iff L 1 hL (by omega)).mpr rfl
  have hn2 : negMod L (L - 1) = 1 := (negMod_eq_one_iff L (L - 1) hL (by omega)).mpr rfl
  rw [hn0, hn1, hn2]
  let a0 := shiftPow L 0 y0
  let a1 := shiftPow L (L - 1) y1
  let a2 := shiftPow L 1 (y2 L)
  have hexp : normSq L (fun i => a0 i + a1 i + a2 i) =
      normSq L a0 + normSq L a1 + normSq L a2 +
      2 * dot L a0 a1 + 2 * dot L a0 a2 + 2 * dot L a1 a2 := by
    rw [normSq_add, normSq_add, dot_add_left]; omega
  rw [hexp]
  have h0 : normSq L a0 = 225 := normSq_y0 L hL
  have h1 : normSq L a1 = 41 := by
    unfold normSq a1; rw [dot_shiftPow_shiftPow L hL1, add_negMod_self L (L - 1) hL1]; exact normSq_y1 L hL
  have h2 : normSq L a2 = 41 := by
    unfold normSq a2; rw [dot_shiftPow_shiftPow L hL1, add_negMod_self L 1 hL1]; exact normSq_y2 L hL
  have h01 : dot L a0 a1 = 75 := by
    have h := dot_y0_shift_y1 L hL (L - 1) (by omega)
    have hne : L - 1 ≠ 0 := by omega
    simp only [a0, a1, shiftPow] at h ⊢
    rw [h]; simp [hne]
  have h02 : dot L a0 a2 = 75 := by
    have h := dot_y0_shift_y2 L hL 1 (by omega)
    change dot L y0 (shiftPow L 1 (y2 L)) = 75
    rw [h]; simp
  have h12 : dot L a1 a2 = 25 := by
    unfold a1 a2
    rw [dot_shiftPow_shiftPow L hL1 (L - 1) 1 y1 (y2 L), hn2,
        Nat.mod_eq_of_lt (by omega : 1 + 1 < L)]
    rw [dot_y1_shift_y2 L hL 2 (by omega)]; simp
  rw [h0, h1, h2, h01, h02, h12]
  decide

/-- **EXACT CLOSED-FORM SDP OBJECTIVE FOR EVERY `L >= 3`:**
    `quadForm L y0 y1 (y2 L) = 128 * D_L * 657 + 210 * D_L + 1922 * 3^(L - 2)`. -/
theorem bandeira103_all_L_sdp_obj_exact (L : Nat) (hL : L ≥ 3) :
    quadForm L y0 y1 (y2 L) = 128 * D_L L * 657 + 210 * D_L L + 1922 * (3 : Int) ^ (L - 2) := by
  have hL1 : L ≥ 1 := by omega
  unfold quadForm
  rw [blockForm_diag L 0 hL, blockForm_diag L 1 hL, blockForm_diag L 2 hL,
      blockForm_01 L hL, blockForm_02 L hL,
      normSq_y0 L hL, normSq_y1 L hL, normSq_y2 L hL]
  have h01_0 : dot L y0 y1 = 60 := by
    have h := dot_y0_shift_y1 L hL 0 (by omega)
    have hne : (0 : Nat) ≠ L - 1 := by omega
    simp only [shiftPow] at h; rw [h]; simp [hne]
  have h01_m1 : dot L y0 (rotM1 L y1) = 75 := by
    have h := dot_y0_shift_y1 L hL (L - 1) (by omega)
    have hne : L - 1 ≠ 0 := by omega
    rw [← dot_congr_right (fun i hi => shiftPow_pred_eq_rotM1 L hL1 y1 i hi), h]
    simp [hne]
  have h02_0 : dot L y0 (y2 L) = 60 := by
    have h := dot_y0_shift_y2 L hL 0 (by omega)
    simp only [shiftPow] at h; rw [h]; simp
  have h02_1 : dot L y0 (rot1 L (y2 L)) = 75 := by
    have h := dot_y0_shift_y2 L hL 1 (by omega)
    change dot L y0 (shiftPow L 1 (y2 L)) = 75
    rw [h]; simp
  have h12 : blockForm L 1 2 y1 (y2 L) =
      124 * D_L L * 40 + 16 * qWeight L (L - 2) + 40 * qWeight L (L - 1) + 25 * qWeight L 0 := by
    unfold blockForm
    have h : sumNat L (fun s => xCoeff L 1 2 s * dot L y1 (shiftPow L s (y2 L))) =
        sumNat L (fun s => (if s = 1 then 124 * D_L L * 40 else 0) +
                           ((if s = 0 then 16 * qWeight L (L - 2) else 0) +
                            ((if s = 1 then 40 * qWeight L (L - 1) else 0) +
                             (if s = 2 then 25 * qWeight L 0 else 0)))) := by
      apply sumNat_congr; intro s hs
      rw [dot_y1_shift_y2 L hL s hs]
      have hx : xCoeff L 1 2 s = (if s = 1 then 124 * D_L L else 0) + qWeight L ((s + L - 2) % L) := by
        simp [xCoeff]
      rw [hx]
      by_cases hs0 : s = 0
      · subst hs0
        have hlt : L - 2 < L := by omega
        have hm : (0 + L - 2) % L = L - 2 := by rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]
        rw [hm]; simp; omega
      · by_cases hs1 : s = 1
        · subst hs1
          have hlt : L - 1 < L := by omega
          have hm : (1 + L - 2) % L = L - 1 := by
            have : 1 + L - 2 = L - 1 := by omega
            rw [this, Nat.mod_eq_of_lt hlt]
          rw [hm]; simp; omega
        · by_cases hs2 : s = 2
          · subst hs2
            have hm : (2 + L - 2) % L = 0 := by
              have : 2 + L - 2 = L := by omega
              rw [this, Nat.mod_self]
            rw [hm]; simp; omega
          · simp [hs0, hs1, hs2]
    rw [h, sumNat_add, sumNat_add, sumNat_add,
        sumNat_single L 1 _ (by omega), sumNat_single L 0 _ (by omega),
        sumNat_single L 1 _ (by omega), sumNat_single L 2 _ (by omega)]
    omega
  have hqw : 16 * qWeight L (L - 2) + 40 * qWeight L (L - 1) + 25 * qWeight L 0 =
      25 * D_L L + 961 * (3 : Int) ^ (L - 2) := by
    unfold qWeight D_L
    have he1 : L - (L - 2) = 2 := by omega
    have he2 : L - (L - 1) = 1 := by omega
    have he3 : L - 1 = (L - 2) + 1 := by omega
    have he4 : L = (L - 2) + 2 := by omega
    rw [he1, he2, Nat.sub_zero, Int.pow_zero, Int.one_mul, he3, Int.pow_succ (3 : Int) (L - 2)]
    have h3L : (3 : Int) ^ L = (3 : Int) ^ (L - 2) * 9 := by
      conv => lhs; rw [he4]
      rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc]; rfl
    rw [h3L]
    have h42 : (4 : Int) ^ 2 = 16 := by decide
    have h41 : (4 : Int) ^ 1 = 4 := by decide
    rw [h42, h41]; omega
  rw [h01_0, h01_m1, h02_0, h02_1, h12]; omega

/-- **STRICT INTEGRALITY GAP FOR EVERY `L >= 3`:**
    Normalized gap `> 105 / 64 = 1.640625` uniformly for ALL `L >= 3`. -/
theorem bandeira103_all_L_strict_gap (L : Nat) (hL : L ≥ 3) :
    quadForm L y0 y1 (y2 L) > 128 * D_L L * 657 ∧
    quadForm L y0 y1 (y2 L) - 128 * D_L L * 657 > 210 * D_L L := by
  rw [bandeira103_all_L_sdp_obj_exact L hL]
  have hD : 0 < D_L L := D_L_pos L (by omega)
  have h3 : 0 < (3 : Int) ^ (L - 2) := pow3_pos (L - 2)
  constructor <;> omega

/-- **HEADLINE MASTER THEOREM (THEOREM A): EXPLICIT ALL-`L >= 3` DETERMINISTIC NON-TIGHTNESS
    INSTANCES FOR THE MRA CIRCULANT DNN SDP RELAXATION (BANDEIRA 2016, EQ. 115).**
    Certifies for every `L >= 3` that the explicit deterministic `n = 3` non-MRA instance `Y^(L)`
    and rational block-circulant matrix `X^(L)` satisfy all Eq. (115) constraints (with PSD over
    integer test vectors `v0, v1, v2 : Nat -> Int`), `OPT_int(Y^(L)) = 657`, and
    `Tr(C^(L) X^(L)) > 657`. This is a deterministic relaxation non-tightness theorem, NOT a
    formalization or disproof of the probabilistic Gaussian MRA question in Open Problem 10.3. -/
theorem bandeira103_all_L_complete_nontightness (L : Nat) (hL : L ≥ 3) :
    (0 < 128 * D_L L) ∧
    (∀ a b s, 0 ≤ xCoeff L a b s) ∧
    (∀ a s, xCoeff L a a s = if s = 0 then 128 * D_L L else 0) ∧
    (∀ a b, a < 3 → b < 3 → sumNat L (fun s => xCoeff L a b s) = 128 * D_L L) ∧
    (∀ a b s, a < 3 → b < 3 → s < L → xCoeff L b a s = xCoeff L a b (negMod L s)) ∧
    (∀ v0 v1 v2, 0 ≤ quadForm L v0 v1 v2) ∧
    (∀ s0 s1 s2, intObj L s0 s1 s2 ≤ 657) ∧
    (intObj L 0 1 (L - 1) = 657) ∧
    (quadForm L y0 y1 (y2 L) > 128 * D_L L * 657) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD := D_L_pos L (by omega); omega
  · exact bandeira103_all_L_entrywise_nonneg L hL
  · exact bandeira103_all_L_diag_identity L
  · exact bandeira103_all_L_row_sums L hL
  · exact bandeira103_all_L_symmetry L hL
  · exact bandeira103_all_L_psd L hL
  · exact bandeira103_all_L_int_upper_bound L hL
  · exact bandeira103_all_L_int_attained L hL
  · exact (bandeira103_all_L_strict_gap L hL).1

/-! ### Section 7: Standalone Elementary Integer Inequalities (Auxiliary Arithmetic Only)

    VERIFICATION BOUNDARY: The five lemmas below are purely elementary integer inequalities
    (AM-GM, discrete Cauchy-Schwarz over `Z`, and integer polynomial bounds on a free integer
    parameter `pi_num`). None of them mentions a Gaussian expectation, a kernel matrix, or
    `OPT_int^pop`. They do NOT formalize Theorem B, Theorem C, or any mixture extension — all
    large-sample Gaussian MRA results live strictly in the paper prose and numerical scripts. -/

/-- Auxiliary elementary integer AM-GM inequality (`(A - B)^2 >= 0` over `Int`).
    Does not formalize any Gaussian expectation or kernel matrix. -/
theorem bandeira103_schur_square_diag_amgm (L : Nat) (A B : Int) :
    2 * A * B + ((L : Int) - 2) * (B * B) ≤ A * A + ((L : Int) - 1) * (B * B) := by
  have hsq : 0 ≤ (A - B) * (A - B) := int_sq_nonneg (A - B)
  have hexp : (A - B) * (A - B) = A * A - 2 * A * B + B * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B A, Int.mul_assoc 2 A B]; omega
  have hL : ((L : Int) - 1) * (B * B) - ((L : Int) - 2) * (B * B) = B * B := by
    rw [← Int.sub_mul]
    have h1 : ((L : Int) - 1) - ((L : Int) - 2) = 1 := by omega
    rw [h1, Int.one_mul]
  omega

/-- Auxiliary elementary discrete Cauchy-Schwarz inequality over `Z^L`.
    Does not formalize the Hölder Schur-Square kernel or any Gaussian expectation. -/
theorem bandeira103_holder_schur_square_cauchy_schwarz (L k : Nat) (hL : L ≥ 1) (u : Nat → Int) :
    2 * sumNat L (fun m => u m * u ((k + negMod L m) % L)) ≤
    2 * sumNat L (fun m => u m * u m) := by
  let g : Nat → Int := fun m => u ((k + negMod L m) % L)
  have hsq : 0 ≤ sumNat L (fun m => (u m - g m) * (u m - g m)) := by
    apply sumNat_nonneg; intro m _; exact int_sq_nonneg _
  have hexp : sumNat L (fun m => (u m - g m) * (u m - g m)) =
      sumNat L (fun m => u m * u m) - 2 * sumNat L (fun m => u m * g m) +
      sumNat L (fun m => g m * g m) := by
    have h1 : ∀ m, (u m - g m) * (u m - g m) = u m * u m - 2 * (u m * g m) + g m * g m := by
      intro m; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (g m) (u m)]; omega
    rw [sumNat_congr (fun m _ => h1 m), sumNat_add, sumNat_sub, sumNat_mul_left]
  have hshift_k : ∀ s (f : Nat → Int), sumNat L (fun m => f ((s + m) % L)) = sumNat L f := by
    intro s
    induction s with
    | zero =>
      intro f; apply sumNat_congr; intro m hm; rw [Nat.zero_add, Nat.mod_eq_of_lt hm]
    | succ r ih =>
      intro f
      have hc : sumNat L (fun m => f ((r + 1 + m) % L)) =
                sumNat L (fun m => f ((r + (m + 1) % L) % L)) := by
        apply sumNat_congr; intro m _; congr 1
        rw [Nat.add_mod r ((m + 1) % L) L, Nat.mod_mod, ← Nat.add_mod]
        have : r + 1 + m = r + (m + 1) := by omega
        rw [this]
      rw [hc, sumNat_shift1 L hL (fun m => f ((r + m) % L)), ih f]
  have hgm : sumNat L (fun m => g m * g m) = sumNat L (fun m => u m * u m) := by
    simp only [g]
    rw [sumNat_negMod L hL (fun m => u ((k + m) % L) * u ((k + m) % L))]
    exact hshift_k k (fun m => u m * u m)
  rw [hgm] at hexp
  dsimp only [g] at hsq hexp
  omega

/-- Auxiliary elementary integer sign lemma and polynomial inequality in a free integer `pi_num`.
    Does not formalize the `L = 4` kernel matrix or any Gaussian expectation. -/
theorem bandeira103_L4_factored_kernel_nonneg_and_gap :
    (∀ (M s2 c : Int), (s2 = 1 ∨ s2 = -1) → -M ≤ c → c ≤ M → 0 ≤ (1 + s2) * (M + c)) ∧
    (∀ (pi_num : Int), 314159 ≤ pi_num → pi_num ≤ 314160 →
      80000000000 + pi_num * pi_num > 568800 * pi_num ∧ (1422 : Int) > 1413) := by
  constructor
  · intro M s2 c hs2 hc1 _
    rcases hs2 with rfl | rfl
    · omega
    · simp
  · intro pi_num hlo _
    constructor
    · have hd : 29759 ≤ pi_num - 284400 := by omega
      have hsq : 29759 * 29759 ≤ (pi_num - 284400) * (pi_num - 284400) :=
        Int.mul_le_mul hd hd (by decide) (by omega)
      have hexp : (pi_num - 284400) * (pi_num - 284400) =
          pi_num * pi_num - 568800 * pi_num + 80883360000 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      omega
    · decide

/-- Auxiliary elementary integer bounds in a free integer `pi_num`.
    Does not formalize the `L = 3` Gaussian MRA population value. -/
theorem bandeira103_L3_schur_square_gap (pi_num : Int) (hlo : 31415 ≤ pi_num) (_ : pi_num ≤ 31416) :
    (2 * (pi_num * pi_num) > 1971360000) ∧
    (270000000 < 8600 * pi_num) ∧
    ((1110 : Int) > 1075) := by
  have hsq : 31415 * 31415 ≤ pi_num * pi_num :=
    Int.mul_le_mul hlo hlo (by decide) (by omega)
  refine ⟨by omega, by omega, by decide⟩

/-- Auxiliary elementary integer inequality in `L` and a free integer `pi_num`.
    Does not formalize Theorem B or any Gaussian expectation. -/
theorem bandeira103_schur_square_quadratic_growth (L : Nat) (pi_num : Int)
    (hlo : 31415 ≤ pi_num) (hL : L ≥ 3) :
    100 * (pi_num * pi_num) * ((L : Int) - 1) ≥ 61 * (16 * 100000000) * ((L : Int) - 1) := by
  have hsq : 31415 * 31415 ≤ pi_num * pi_num :=
    Int.mul_le_mul hlo hlo (by decide) (by omega)
  have h1 : (61 : Int) * (16 * 100000000) ≤ 100 * (pi_num * pi_num) := by omega
  have hLpos : (0 : Int) ≤ (L : Int) - 1 := by omega
  exact Int.mul_le_mul_of_nonneg_right h1 hLpos

end BandeiraAllL
