/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

Exact Seidel matrix definition, polynomial determinant (Laplace expansion over Z[x]),
first-principles proof of 2^(N-1) | P(2y - 1) and 2^(d-1) | Q(2y - 1), exact trace and
Frobenius-norm identities, and symbolic characteristic polynomial of I_n - J_n.
-/
import EquiangularParity.IntPoly

namespace EquiangularParity
open IntPoly

/-! ## 1. Polynomial Matrix Determinant via Laplace Expansion -/

def signInt (i : Nat) : Int := if i % 2 = 0 then 1 else -1

theorem signInt_succ (i : Nat) : signInt (i + 1) = -signInt i := by
  unfold signInt
  by_cases hi : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [hi, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [hi, h1]

theorem signInt_mul_neg (a b : Nat) :
    signInt a * signInt b + signInt a * signInt (b + 1) = 0 := by
  rw [signInt_succ, Int.mul_neg]
  omega

def skipIdx {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_ne {n : Nat} (r : Fin (n + 1)) (i : Fin n) : skipIdx r i ≠ r := by
  unfold skipIdx
  split <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega

theorem skipIdx_comm {n : Nat} {i k : Nat} (hi : i < n + 2) (hk : k < n + 2) (hik : i < k)
    (r : Fin n) :
    skipIdx ⟨i, hi⟩ (skipIdx ⟨k - 1, by omega⟩ r) =
    skipIdx ⟨k, hk⟩ (skipIdx ⟨i, by omega⟩ r) := by
  apply Fin.ext
  unfold skipIdx
  by_cases h1 : r.val < i
  · have h2 : r.val < k - 1 := by omega
    have h3 : r.val < k := by omega
    simp [h1, h2, h3]
  · by_cases h2 : r.val < k - 1
    · have h4 : r.val + 1 < k := by omega
      simp [h1, h2, h4]
    · have h4 : ¬ r.val + 1 < i := by omega
      have h5 : ¬ r.val + 1 < k := by omega
      simp [h1, h2, h4, h5]

def minor {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → IntPoly) (r : Fin (n + 1)) :
    Fin n → Fin n → IntPoly :=
  fun i j => M (skipIdx r i) ⟨j.val + 1, by omega⟩

def detPoly : {n : Nat} → (Fin n → Fin n → IntPoly) → IntPoly
  | 0, _ => 1
  | n + 1, M =>
    sumPoly (n + 1) (fun i =>
      if h : i < n + 1 then
        scale (signInt i) (M ⟨i, h⟩ ⟨0, by omega⟩ * detPoly (minor M ⟨i, h⟩))
      else 0)

theorem detPoly_congr {n : Nat} {M₁ M₂ : Fin n → Fin n → IntPoly}
    (h : ∀ i j, M₁ i j = M₂ i j) : detPoly M₁ = detPoly M₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [detPoly]
    apply sumPoly_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    rw [h ⟨i, hi⟩ ⟨0, by omega⟩]
    congr 2
    apply ih
    intro r c
    exact h (skipIdx ⟨i, hi⟩ r) ⟨c.val + 1, by omega⟩

theorem detPoly_compose {n : Nat} (M : Fin n → Fin n → IntPoly) (q : IntPoly) :
    compose (detPoly M) q = detPoly (fun i j => compose (M i j) q) := by
  induction n with
  | zero => exact compose_one q
  | succ n ih =>
    simp only [detPoly]
    -- compose commutes with sumPoly
    have hsum : ∀ k : Nat, ∀ f : Nat → IntPoly,
        compose (sumPoly k f) q = sumPoly k (fun i => compose (f i) q) := by
      intro k f
      induction k with
      | zero => exact compose_zero q
      | succ k ihk => rw [sumPoly_succ, sumPoly_succ, compose_add, ihk]
    rw [hsum]
    apply sumPoly_congr
    intro i hi
    simp only [hi, ↓reduceDIte, compose_scale, compose_mul]
    rw [ih (minor M ⟨i, hi⟩)]
    rfl

/-! ### Column Operations and Multilinearity -/

def updateCol {n : Nat} (M : Fin n → Fin n → IntPoly) (col : Fin n)
    (v : Fin n → IntPoly) : Fin n → Fin n → IntPoly :=
  fun i j => if j = col then v i else M i j

theorem minor_updateCol_zero {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → IntPoly)
    (v : Fin (n + 1) → IntPoly) (r : Fin (n + 1)) :
    minor (updateCol M ⟨0, by omega⟩ v) r = minor M r := by
  funext i j
  simp [minor, updateCol]

theorem minor_updateCol_succ {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → IntPoly)
    (c : Fin n) (v : Fin (n + 1) → IntPoly) (r : Fin (n + 1)) :
    minor (updateCol M ⟨c.val + 1, by omega⟩ v) r =
    updateCol (minor M r) c (fun i => v (skipIdx r i)) := by
  funext i j
  simp only [minor, updateCol]
  have hiff : ((⟨j.val + 1, by omega⟩ : Fin (n + 1)) = ⟨c.val + 1, by omega⟩) ↔ (j = c) := by
    constructor
    · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv; exact hv
    · intro h; subst h; rfl
  by_cases hj : j = c
  · simp [hj]
  · have h1 : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨c.val + 1, by omega⟩ :=
      fun h => hj (hiff.mp h)
    simp [hj, h1]

theorem detPoly_updateCol_add {n : Nat} (M : Fin n → Fin n → IntPoly) (col : Fin n)
    (u v : Fin n → IntPoly) :
    detPoly (updateCol M col (fun i => u i + v i)) =
    detPoly (updateCol M col u) + detPoly (updateCol M col v) := by
  induction n with
  | zero => exact Fin.elim0 col
  | succ n ih =>
    rcases col with ⟨cv, hcv⟩
    cases cv with
    | zero =>
      simp only [detPoly]
      rw [← sumPoly_add]
      apply sumPoly_congr
      intro i hi
      simp only [hi, ↓reduceDIte, updateCol, ↓reduceIte, minor_updateCol_zero]
      rw [right_distrib, scale_add]
    | succ c =>
      simp only [detPoly]
      rw [← sumPoly_add]
      apply sumPoly_congr
      intro i hi
      have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨c + 1, hcv⟩ := by
        intro h; exact Nat.succ_ne_zero c (congrArg Fin.val h).symm
      simp only [hi, ↓reduceDIte, updateCol, hne, ↓reduceIte]
      rw [minor_updateCol_succ M ⟨c, by omega⟩ (fun r => u r + v r),
          minor_updateCol_succ M ⟨c, by omega⟩ u,
          minor_updateCol_succ M ⟨c, by omega⟩ v,
          ih (minor M ⟨i, hi⟩) ⟨c, by omega⟩ (fun r => u (skipIdx ⟨i, hi⟩ r))
             (fun r => v (skipIdx ⟨i, hi⟩ r)),
          left_distrib, scale_add]

theorem detPoly_updateCol_scale {n : Nat} (M : Fin n → Fin n → IntPoly) (col : Fin n)
    (p : IntPoly) (v : Fin n → IntPoly) :
    detPoly (updateCol M col (fun i => p * v i)) =
    p * detPoly (updateCol M col v) := by
  induction n with
  | zero => exact Fin.elim0 col
  | succ n ih =>
    rcases col with ⟨cv, hcv⟩
    cases cv with
    | zero =>
      simp only [detPoly]
      rw [← sumPoly_mul_left]
      apply sumPoly_congr
      intro i hi
      simp only [hi, ↓reduceDIte, updateCol, ↓reduceIte, minor_updateCol_zero]
      rw [mul_assoc, scale_mul_right]
    | succ c =>
      simp only [detPoly]
      rw [← sumPoly_mul_left]
      apply sumPoly_congr
      intro i hi
      have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨c + 1, hcv⟩ := by
        intro h; exact Nat.succ_ne_zero c (congrArg Fin.val h).symm
      simp only [hi, ↓reduceDIte, updateCol, hne, ↓reduceIte]
      rw [minor_updateCol_succ M ⟨c, by omega⟩ (fun r => p * v r),
          minor_updateCol_succ M ⟨c, by omega⟩ v,
          ih (minor M ⟨i, hi⟩) ⟨c, by omega⟩ (fun r => v (skipIdx ⟨i, hi⟩ r))]
      rw [← mul_assoc, mul_comm (M ⟨i, hi⟩ ⟨0, by omega⟩) p, mul_assoc, scale_mul_right]

theorem detPoly_col_scale {n : Nat} (M : Fin n → Fin n → IntPoly) (col : Fin n) (p : IntPoly) :
    detPoly (updateCol M col (fun i => p * M i col)) = p * detPoly M := by
  have h := detPoly_updateCol_scale M col p (fun i => M i col)
  have hself : updateCol M col (fun i => M i col) = M := by
    funext i j; simp only [updateCol]; by_cases heq : j = col
    · subst heq; simp
    · simp [heq]
  rw [hself] at h
  exact h

/-- Alternating property for columns 0 and 1: if col 0 = col 1, then `detPoly M = 0`. -/
theorem detPoly_eq_zero_of_col0_eq_col1 {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → IntPoly)
    (heq : ∀ r, M r ⟨0, by omega⟩ = M r ⟨1, by omega⟩) :
    detPoly M = 0 := by
  -- Expand detPoly M along col 0 and minor along col 1 into a double sum over i, k < n + 2 (i ≠ k)
  let term : Nat → Nat → IntPoly := fun i k =>
    if hi : i < n + 2 then
      if hk : k < n + 2 then
        if hik : i < k then
          scale (signInt i * signInt (k - 1))
            (M ⟨i, hi⟩ ⟨0, by omega⟩ * (M ⟨k, hk⟩ ⟨1, by omega⟩ *
              detPoly (minor (minor M ⟨i, hi⟩) ⟨k - 1, by omega⟩)))
        else if hki : k < i then
          scale (signInt i * signInt k)
            (M ⟨i, hi⟩ ⟨0, by omega⟩ * (M ⟨k, hk⟩ ⟨1, by omega⟩ *
              detPoly (minor (minor M ⟨i, hi⟩) ⟨k, by omega⟩)))
        else 0
      else 0
    else 0
  -- First show detPoly M = ∑_{i < n+2} ∑_{k < n+2} term i k
  have hdouble : detPoly M = sumPoly (n + 2) (fun i => sumPoly (n + 2) (fun k => term i k)) := by
    simp only [detPoly]
    apply sumPoly_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    rw [← sumPoly_mul_left, ← sumPoly_scale]
    -- Show ∑_{j < n+1} f(j) = ∑_{k < n+2} term i k (skipping k = i where term i i = 0)
    have hsplit :
        sumPoly (n + 2) (fun k => term i k) =
        sumPoly (n + 1) (fun j =>
          if hj : j < n + 1 then
            scale (signInt i)
              (M ⟨i, hi⟩ ⟨0, by omega⟩ *
                scale (signInt j)
                  (minor M ⟨i, hi⟩ ⟨j, hj⟩ ⟨0, by omega⟩ *
                    detPoly (minor (minor M ⟨i, hi⟩) ⟨j, hj⟩)))
          else 0) := by
      -- Prove by comparing prefix < i (k = j) and suffix > i (k = j + 1)
      have hgen : ∀ m : Nat, m ≤ n + 1 →
          sumPoly (if m ≤ i then m else m + 1) (fun k => term i k) =
          sumPoly m (fun j =>
            if hj : j < n + 1 then
              scale (signInt i)
                (M ⟨i, hi⟩ ⟨0, by omega⟩ *
                  scale (signInt j)
                    (minor M ⟨i, hi⟩ ⟨j, hj⟩ ⟨0, by omega⟩ *
                      detPoly (minor (minor M ⟨i, hi⟩) ⟨j, hj⟩)))
            else 0) := by
        intro m
        induction m with
        | zero =>
          intro _
          have h0 : 0 ≤ i := Nat.zero_le i
          simp [h0, sumPoly]
        | succ m ihm =>
          intro hm
          by_cases hmi : m < i
          · have hle1 : m ≤ i := by omega
            have hle2 : m + 1 ≤ i := by omega
            simp only [hle1, hle2, ↓reduceIte] at ihm ⊢
            rw [sumPoly_succ, sumPoly_succ, ihm (by omega)]
            congr 1
            have hmn : m < n + 1 := by omega
            have hmn2 : m < n + 2 := by omega
            have hnotlt : ¬ i < m := by omega
            simp only [term, hi, hmn2, hnotlt, hmi, hmn, ↓reduceDIte, minor, skipIdx,
                       scale_mul_right, scale_scale]
          · by_cases hmeq : m = i
            · subst hmeq
              have hle1 : m ≤ m := Nat.le_refl m
              have hnot2 : ¬ m + 1 ≤ m := by omega
              simp only [hle1, hnot2, ↓reduceIte] at ihm ⊢
              rw [sumPoly_succ (m + 1), sumPoly_succ m, sumPoly_succ m, ihm (by omega)]
              have hdiag : term m m = 0 := by
                have hnotlt : ¬ m < m := by omega
                simp [term, hi, hnotlt]
              rw [hdiag, add_zero]
              congr 1
              have hmn : m < n + 1 := by omega
              have hm1n2 : m + 1 < n + 2 := by omega
              have hlt : m < m + 1 := by omega
              have hnotm : ¬ m < m := by omega
              have hsub : m + 1 - 1 = m := by omega
              simp only [term, hi, hm1n2, hlt, hmn, ↓reduceDIte, minor, skipIdx, hnotm,
                         scale_mul_right, scale_scale, hsub]
            · have hgt : i < m := by omega
              have hnot1 : ¬ m ≤ i := by omega
              have hnot2 : ¬ m + 1 ≤ i := by omega
              simp only [hnot1, hnot2, ↓reduceIte] at ihm ⊢
              rw [sumPoly_succ (m + 1), ihm (by omega), sumPoly_succ m]
              congr 1
              have hmn : m < n + 1 := by omega
              have hm1n2 : m + 1 < n + 2 := by omega
              have hlt : i < m + 1 := by omega
              have hnotm : ¬ m < i := by omega
              have hsub : m + 1 - 1 = m := by omega
              simp only [term, hi, hm1n2, hlt, hmn, ↓reduceDIte, minor, skipIdx, hnotm,
                         scale_mul_right, scale_scale, hsub]
      have hfin := hgen (n + 1) (Nat.le_refl _)
      by_cases hni : n + 1 ≤ i
      · -- impossible since i < n + 2 => i = n + 1!
        have hieq : i = n + 1 := by omega
        simp only [hni, ↓reduceIte] at hfin
        rw [sumPoly_succ (n + 1), hfin]
        have hdiag : term i (n + 1) = 0 := by
          subst hieq
          have hnotlt : ¬ (n + 1) < (n + 1) := by omega
          simp [term, hi, hnotlt]
        rw [hdiag, add_zero]
      · simp only [hni, ↓reduceIte] at hfin
        exact hfin
    rw [hsplit]
    apply sumPoly_congr
    intro j hj
    simp only [hj, ↓reduceDIte]
  -- Now show term i k + term k i = 0 for ALL i, k < n + 2!
  have hskew : ∀ i k, i < n + 2 → k < n + 2 → term i k + term k i = 0 := by
    intro i k hi hk
    by_cases hik : i < k
    · have hnotki : ¬ k < i := by omega
      have hmin_eq : minor (minor M ⟨i, hi⟩) ⟨k - 1, by omega⟩ =
          minor (minor M ⟨k, hk⟩) ⟨i, by omega⟩ := by
        funext r c
        simp only [minor]
        rw [skipIdx_comm hi hk hik r]
      have hM_eq : M ⟨i, hi⟩ ⟨0, by omega⟩ * M ⟨k, hk⟩ ⟨1, by omega⟩ =
          M ⟨k, hk⟩ ⟨0, by omega⟩ * M ⟨i, hi⟩ ⟨1, by omega⟩ := by
        rw [heq ⟨i, hi⟩, heq ⟨k, hk⟩, mul_comm]
      have hprod :
          M ⟨i, hi⟩ ⟨0, by omega⟩ * (M ⟨k, hk⟩ ⟨1, by omega⟩ *
            detPoly (minor (minor M ⟨i, hi⟩) ⟨k - 1, by omega⟩)) =
          M ⟨k, hk⟩ ⟨0, by omega⟩ * (M ⟨i, hi⟩ ⟨1, by omega⟩ *
            detPoly (minor (minor M ⟨k, hk⟩) ⟨i, by omega⟩)) := by
        rw [hmin_eq, ← mul_assoc, ← mul_assoc, hM_eq]
      simp only [term, hi, hk, hik, hnotki, ↓reduceDIte]
      rw [hprod, ← scale_add_coeff]
      have hsign : signInt i * signInt (k - 1) + signInt k * signInt i = 0 := by
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [Int.mul_comm (signInt k) (signInt i)]
        conv => lhs; rhs; rw [hk_eq]
        exact signInt_mul_neg i (k - 1)
      rw [hsign, scale_zero]
    · by_cases hki : k < i
      · have hnotik : ¬ i < k := by omega
        have hmin_eq : minor (minor M ⟨k, hk⟩) ⟨i - 1, by omega⟩ =
            minor (minor M ⟨i, hi⟩) ⟨k, by omega⟩ := by
          funext r c
          simp only [minor]
          rw [skipIdx_comm hk hi hki r]
        have hM_eq : M ⟨i, hi⟩ ⟨0, by omega⟩ * M ⟨k, hk⟩ ⟨1, by omega⟩ =
            M ⟨k, hk⟩ ⟨0, by omega⟩ * M ⟨i, hi⟩ ⟨1, by omega⟩ := by
          rw [heq ⟨i, hi⟩, heq ⟨k, hk⟩, mul_comm]
        have hprod :
            M ⟨i, hi⟩ ⟨0, by omega⟩ * (M ⟨k, hk⟩ ⟨1, by omega⟩ *
              detPoly (minor (minor M ⟨i, hi⟩) ⟨k, by omega⟩)) =
            M ⟨k, hk⟩ ⟨0, by omega⟩ * (M ⟨i, hi⟩ ⟨1, by omega⟩ *
              detPoly (minor (minor M ⟨k, hk⟩) ⟨i - 1, by omega⟩)) := by
          rw [← hmin_eq, ← mul_assoc, ← mul_assoc, hM_eq]
        simp only [term, hi, hk, hnotik, hki, ↓reduceDIte]
        rw [hprod, ← scale_add_coeff]
        have hsign : signInt i * signInt k + signInt k * signInt (i - 1) = 0 := by
          have hi_eq : i = (i - 1) + 1 := by omega
          rw [Int.mul_comm (signInt i) (signInt k), Int.add_comm]
          conv => lhs; rhs; rw [hi_eq]
          exact signInt_mul_neg k (i - 1)
        rw [hsign, scale_zero]
      · simp [term, hi, hk, hik, hki, add_zero]
  -- If S = ∑_i ∑_k term i k, then S + S = ∑_i ∑_k (term i k + term k i) = 0, so S = 0!
  rw [hdouble]
  let S := sumPoly (n + 2) (fun i => sumPoly (n + 2) (fun k => term i k))
  have h2S : S + S = 0 := by
    show sumPoly (n + 2) (fun i => sumPoly (n + 2) (fun k => term i k)) +
         sumPoly (n + 2) (fun i => sumPoly (n + 2) (fun k => term i k)) = 0
    conv => lhs; rhs; rw [sumPoly_swap]
    rw [← sumPoly_add]
    apply sumPoly_eq_zero
    intro i hi
    rw [← sumPoly_add]
    apply sumPoly_eq_zero
    intro k hk
    exact hskew i k hi hk
  ext r
  have hr := congrArg (fun p => p.coeff r) h2S
  rw [coeff_add, coeff_zero] at hr
  change S.coeff r = (0 : IntPoly).coeff r
  rw [coeff_zero]
  omega

/-- Adjacent equal columns force `detPoly M = 0`. -/
theorem detPoly_eq_zero_of_adj_cols {n : Nat}
    (M : Fin n → Fin n → IntPoly) {c : Nat} (hc : c + 1 < n)
    (heq : ∀ r, M r ⟨c, by omega⟩ = M r ⟨c + 1, by omega⟩) :
    detPoly M = 0 := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    cases c with
    | zero =>
      cases n with
      | zero => omega
      | succ n' => exact detPoly_eq_zero_of_col0_eq_col1 M heq
    | succ c' =>
      simp only [detPoly]
      apply sumPoly_eq_zero
      intro i hi
      simp only [hi, ↓reduceDIte]
      have hmin : detPoly (minor M ⟨i, hi⟩) = 0 :=
        ih (minor M ⟨i, hi⟩) (by omega) (fun r => heq (skipIdx ⟨i, hi⟩ r))
      rw [hmin, mul_zero, scale_p_zero]

def swapCols {n : Nat} (M : Fin n → Fin n → IntPoly) (c₁ c₂ : Fin n) :
    Fin n → Fin n → IntPoly :=
  fun i j => if j = c₁ then M i c₂ else if j = c₂ then M i c₁ else M i j

theorem detPoly_swap_adj {n : Nat} (M : Fin n → Fin n → IntPoly) {c : Nat} (hc : c + 1 < n) :
    detPoly (swapCols M ⟨c, by omega⟩ ⟨c + 1, hc⟩) = -detPoly M := by
  let c0 : Fin n := ⟨c, by omega⟩
  let c1 : Fin n := ⟨c + 1, hc⟩
  have hne : c0 ≠ c1 := by
    intro h; exact Nat.ne_of_lt (Nat.lt_succ_self c) (congrArg Fin.val h)
  let u : Fin n → IntPoly := fun i => M i c0
  let v : Fin n → IntPoly := fun i => M i c1
  let M_uv := updateCol (updateCol M c0 (fun i => u i + v i)) c1 (fun i => u i + v i)
  have hzero : detPoly M_uv = 0 := by
    apply detPoly_eq_zero_of_adj_cols M_uv hc
    intro r
    simp only [M_uv, updateCol, c0, c1, ↓reduceIte, hne]
  have hexp : detPoly M_uv = detPoly M + detPoly (swapCols M c0 c1) := by
    have h1 := detPoly_updateCol_add (updateCol M c0 (fun i => u i + v i)) c1 u v
    have h2 : detPoly (updateCol (updateCol M c0 (fun i => u i + v i)) c1 u) =
        detPoly (updateCol (updateCol M c1 u) c0 (fun i => u i + v i)) := by
      apply detPoly_congr
      intro i j
      simp only [updateCol]
      by_cases hj1 : j = c1
      · subst hj1; simp [hne.symm]
      · by_cases hj0 : j = c0
        · subst hj0; simp [hne]
        · simp [hj1, hj0]
    have h3 : detPoly (updateCol (updateCol M c0 (fun i => u i + v i)) c1 v) =
        detPoly (updateCol (updateCol M c1 v) c0 (fun i => u i + v i)) := by
      apply detPoly_congr
      intro i j
      simp only [updateCol]
      by_cases hj1 : j = c1
      · subst hj1; simp [hne.symm]
      · by_cases hj0 : j = c0
        · subst hj0; simp [hne]
        · simp [hj1, hj0]
    rw [show M_uv = updateCol (updateCol M c0 (fun i => u i + v i)) c1 (fun i => u i + v i) from rfl,
        h1, h2, h3, detPoly_updateCol_add, detPoly_updateCol_add]
    have hz1 : detPoly (updateCol (updateCol M c1 u) c0 u) = 0 := by
      apply detPoly_eq_zero_of_adj_cols _ hc
      intro r
      show updateCol (updateCol M c1 u) c0 u r c0 = updateCol (updateCol M c1 u) c0 u r c1
      simp only [updateCol, ↓reduceIte, hne.symm]
    have hz2 : detPoly (updateCol (updateCol M c1 v) c0 v) = 0 := by
      apply detPoly_eq_zero_of_adj_cols _ hc
      intro r
      show updateCol (updateCol M c1 v) c0 v r c0 = updateCol (updateCol M c1 v) c0 v r c1
      simp only [updateCol, ↓reduceIte, hne.symm]
    have hM_eq : detPoly (updateCol (updateCol M c1 v) c0 u) = detPoly M := by
      apply detPoly_congr
      intro i j
      simp only [updateCol]
      by_cases hj0 : j = c0
      · subst hj0; simp [u]
      · by_cases hj1 : j = c1
        · subst hj1; simp [hj0, v]
        · simp [hj0, hj1]
    have hS_eq : detPoly (updateCol (updateCol M c1 u) c0 v) = detPoly (swapCols M c0 c1) := by
      apply detPoly_congr
      intro i j
      simp only [updateCol, swapCols]
      by_cases hj0 : j = c0
      · subst hj0; simp [v]
      · by_cases hj1 : j = c1
        · subst hj1; simp [hj0, u]
        · simp [hj0, hj1]
    rw [hz1, hz2, hM_eq, hS_eq, zero_add, add_zero, add_comm]
  rw [hexp] at hzero
  ext r
  have hr := congrArg (fun p => p.coeff r) hzero
  rw [coeff_add, coeff_zero] at hr
  change (detPoly (swapCols M c0 c1)).coeff r = (-detPoly M).coeff r
  rw [coeff_neg]
  omega

/-- Any two distinct equal columns force `detPoly M = 0`. -/
theorem detPoly_eq_zero_of_eq_cols {n : Nat} (M : Fin n → Fin n → IntPoly)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (heq : ∀ r, M r j₁ = M r j₂) :
    detPoly M = 0 := by
  suffices hlt : ∀ d : Nat, ∀ M' : Fin n → Fin n → IntPoly, ∀ a b : Fin n,
      a.val + 1 + d = b.val → (∀ r, M' r a = M' r b) → detPoly M' = 0 by
    by_cases h : j₁.val < j₂.val
    · exact hlt (j₂.val - j₁.val - 1) M j₁ j₂ (by omega) heq
    · have h2 : j₂.val < j₁.val := by
        have hv : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
        omega
      exact hlt (j₁.val - j₂.val - 1) M j₂ j₁ (by omega) (fun r => (heq r).symm)
  intro d
  induction d with
  | zero =>
    intro M' a b hab hcol
    have ha1 : a.val + 1 < n := by omega
    have hb : b = ⟨a.val + 1, ha1⟩ := Fin.ext (by simp; omega)
    have ha : a = ⟨a.val, by omega⟩ := rfl
    apply detPoly_eq_zero_of_adj_cols M' ha1
    intro r
    have h := hcol r
    rw [hb] at h
    exact h
  | succ d ih =>
    intro M' a b hab hcol
    have hb1 : (b.val - 1) + 1 < n := by omega
    have hsw : detPoly (swapCols M' ⟨b.val - 1, by omega⟩ ⟨b.val - 1 + 1, hb1⟩) = -detPoly M' :=
      detPoly_swap_adj M' hb1
    have hb_eq : (⟨b.val - 1 + 1, hb1⟩ : Fin n) = b := Fin.ext (by simp; omega)
    rw [hb_eq] at hsw
    have hz : detPoly (swapCols M' ⟨b.val - 1, by omega⟩ b) = 0 := by
      apply ih (swapCols M' ⟨b.val - 1, by omega⟩ b) a ⟨b.val - 1, by omega⟩ (by simp; omega)
      intro r
      have ha1 : a ≠ ⟨b.val - 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have ha2 : a ≠ b := by
        intro h; have hv := congrArg Fin.val h; omega
      simp [swapCols, ha1, ha2, hcol r]
    rw [hz] at hsw
    ext r
    have hr := congrArg (fun p => p.coeff r) hsw
    rw [coeff_neg, coeff_zero] at hr
    rw [coeff_zero]
    omega

/-- Adding a polynomial multiple of column `j₁` to column `j₂` (`j₁ ≠ j₂`) preserves `detPoly`. -/
theorem detPoly_col_add_mul {n : Nat} (M : Fin n → Fin n → IntPoly)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (p : IntPoly) :
    detPoly (updateCol M j₂ (fun i => M i j₂ + p * M i j₁)) = detPoly M := by
  rw [detPoly_updateCol_add, detPoly_updateCol_scale]
  have hself : updateCol M j₂ (fun i => M i j₂) = M := by
    funext i j; simp only [updateCol]; by_cases h : j = j₂
    · subst h; simp
    · simp [h]
  have hz : detPoly (updateCol M j₂ (fun i => M i j₁)) = 0 := by
    apply detPoly_eq_zero_of_eq_cols _ hne
    intro r
    simp [updateCol, hne]
  rw [hself, hz, mul_zero, add_zero]

/-! ## 2. Seidel Matrices and First-Principles Proof of `2^(N-1) | P(2y - 1)` -/

structure SeidelMatrix (N : Nat) where
  entry : Fin N → Fin N → Int
  symm : ∀ i j, entry i j = entry j i
  diag_zero : ∀ i, entry i i = 0
  off_pm1 : ∀ i j, i ≠ j → entry i j = 1 ∨ entry i j = -1

def adjOfSeidel {N : Nat} (S : SeidelMatrix N) (i j : Fin N) : Int :=
  if i = j then 0 else if S.entry i j = 1 then 0 else 1

theorem seidel_eq_J_sub_I_sub_two_adj {N : Nat} (S : SeidelMatrix N) (i j : Fin N) :
    S.entry i j = 1 - (if i = j then 1 else 0) - 2 * adjOfSeidel S i j := by
  unfold adjOfSeidel
  by_cases hij : i = j
  · subst hij; simp [S.diag_zero]
  · rcases S.off_pm1 i j hij with h1 | hm1
    · simp [hij, h1]
    · simp [hij, hm1]

/-- Characteristic polynomial `P(x) = det(x I_N - S)` in `Z[x]`. -/
def charPoly {N : Nat} (S : SeidelMatrix N) : IntPoly :=
  detPoly (fun i j => if i = j then X else const (-S.entry i j))

/-- Column-subtraction step: subtracting column 0 from columns `1 .. k` preserves `detPoly`. -/
theorem detPoly_sub_col0_prefix {N : Nat} (M : Fin N → Fin N → IntPoly) (hN : 1 ≤ N) :
    ∀ k : Nat, k ≤ N →
      detPoly (fun i j => if 1 ≤ j.val ∧ j.val < k then M i j - M i ⟨0, hN⟩ else M i j) =
      detPoly M := by
  intro k
  induction k with
  | zero =>
    intro _
    apply detPoly_congr
    intro i j
    simp
  | succ k ih =>
    intro hk
    cases k with
    | zero =>
      apply detPoly_congr
      intro i j
      split
      · omega
      · rfl
    | succ k' =>
      let Mprev : Fin N → Fin N → IntPoly :=
        fun i j => if 1 ≤ j.val ∧ j.val < k' + 1 then M i j - M i ⟨0, hN⟩ else M i j
      let jcol : Fin N := ⟨k' + 1, hk⟩
      have hne : (⟨0, hN⟩ : Fin N) ≠ jcol := by
        intro h; exact Nat.succ_ne_zero k' (congrArg Fin.val h).symm
      have hstep := detPoly_col_add_mul Mprev hne (const (-1))
      have hprev_eq : detPoly Mprev = detPoly M := ih (by omega)
      rw [hprev_eq] at hstep
      rw [← hstep]
      apply detPoly_congr
      intro i j
      simp only [updateCol, Mprev, jcol]
      by_cases hj : j = ⟨k' + 1, hk⟩
      · subst hj
        have h1 : 1 ≤ k' + 1 ∧ k' + 1 < k' + 1 + 1 := ⟨Nat.succ_le_succ (Nat.zero_le k'), Nat.lt_succ_self (k' + 1)⟩
        have h2 : ¬ (k' + 1 < k' + 1) := Nat.lt_irrefl (k' + 1)
        have h0 : ¬ (1 ≤ 0) := Nat.not_succ_le_zero 0
        simp only [h1, h2, h0, and_true, and_false, false_and, ↓reduceIte]
        rw [← scale_eq_const_mul, sub_eq_add_neg]
        congr 1
        ext r; rw [coeff_neg, coeff_scale]; omega
      · have hjv : j.val ≠ k' + 1 := fun hv => hj (Fin.ext hv)
        have hiff : (1 ≤ j.val ∧ j.val < k' + 1 + 1) ↔ (1 ≤ j.val ∧ j.val < k' + 1) :=
          ⟨fun ⟨ha, hb⟩ => ⟨ha, by omega⟩, fun ⟨ha, hb⟩ => ⟨ha, by omega⟩⟩
        simp [hj, hiff]

/-- Factoring `2` out of columns `1 .. k` pulls out `2^(k - 1)` (for `1 ≤ k ≤ N`). -/
theorem detPoly_factor_two_prefix {N : Nat} (M : Fin N → Fin N → IntPoly) (_hN : 1 ≤ N) :
    ∀ k : Nat, 1 ≤ k → k ≤ N →
      detPoly (fun i j => if 1 ≤ j.val ∧ j.val < k then scale 2 (M i j) else M i j) =
      scale ((2 : Int) ^ (k - 1)) (detPoly M) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hk
    cases k with
    | zero =>
      rw [Nat.sub_self, Int.pow_zero, scale_one]
      apply detPoly_congr
      intro i j
      split
      · omega
      · rfl
    | succ k' =>
      let Mprev : Fin N → Fin N → IntPoly :=
        fun i j => if 1 ≤ j.val ∧ j.val < k' + 1 then scale 2 (M i j) else M i j
      let jcol : Fin N := ⟨k' + 1, hk⟩
      have hstep := detPoly_col_scale Mprev jcol (const 2)
      have hprev_eq : detPoly Mprev = scale ((2 : Int) ^ k') (detPoly M) := by
        simpa using ih (by omega) (by omega)
      rw [hprev_eq, ← scale_eq_const_mul, scale_scale] at hstep
      have hpow : (2 : Int) ^ (k' + 1) = 2 * (2 : Int) ^ k' := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [Nat.add_sub_cancel, hpow, ← hstep]
      apply detPoly_congr
      intro i j
      simp only [updateCol, Mprev, jcol]
      by_cases hj : j = ⟨k' + 1, hk⟩
      · subst hj
        have h1 : 1 ≤ k' + 1 ∧ k' + 1 < k' + 1 + 1 := ⟨Nat.succ_le_succ (Nat.zero_le k'), Nat.lt_succ_self (k' + 1)⟩
        have h2 : ¬ (k' + 1 < k' + 1) := Nat.lt_irrefl (k' + 1)
        simp only [h1, h2, and_true, and_false, ↓reduceIte, ← scale_eq_const_mul]
      · have hjv : j.val ≠ k' + 1 := fun hv => hj (Fin.ext hv)
        have hiff : (1 ≤ j.val ∧ j.val < k' + 1 + 1) ↔ (1 ≤ j.val ∧ j.val < k' + 1) :=
          ⟨fun ⟨ha, hb⟩ => ⟨ha, by omega⟩, fun ⟨ha, hb⟩ => ⟨ha, by omega⟩⟩
        simp [hj, hiff]

/-- MAIN DETERMINANT DIVISIBILITY THEOREM (First Principles):
    For EVERY `N ≥ 1` and EVERY `N × N` Seidel matrix `S`,
    `2^(N - 1)` divides `P(2y - 1) = det((2y - 1) I_N - S)` in `Z[y]`! -/
theorem seidel_charPoly_shift_div_pow2 {N : Nat} (hN : 1 ≤ N) (S : SeidelMatrix N) :
    PolyDivBy ((2 : Int) ^ (N - 1)) (compTwoSubOne (charPoly S)) := by
  -- Step 1: Write (2y - 1) I - S = 2 B(y) - J, where B_{ij}(y) = y * δ_{ij} + A_{ij}
  let B : Fin N → Fin N → IntPoly :=
    fun i j => if i = j then X else const (adjOfSeidel S i j)
  let M : Fin N → Fin N → IntPoly :=
    fun i j => scale 2 (B i j) - 1
  have hcomp : compTwoSubOne (charPoly S) = detPoly M := by
    unfold compTwoSubOne charPoly
    rw [detPoly_compose]
    apply detPoly_congr
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, M, B, compose_X]
    · simp only [hij, ↓reduceIte, M, B, compose_const]
      have hs := seidel_eq_J_sub_I_sub_two_adj S i j
      simp only [hij, ↓reduceIte] at hs
      ext k
      rw [coeff_const, coeff_sub, coeff_scale, coeff_const, coeff_one]
      split <;> omega
  -- Step 2: Subtract col 0 from cols 1..N-1
  have hsub := detPoly_sub_col0_prefix M hN N (Nat.le_refl N)
  -- Step 3: Define reduced matrix M_red (col 0 = M i 0, col j ≥ 1 = B i j - B i 0)
  let M_red : Fin N → Fin N → IntPoly :=
    fun i j => if 1 ≤ j.val then B i j - B i ⟨0, hN⟩ else M i j
  have hmatch :
      (fun i j => if 1 ≤ j.val ∧ j.val < N then M i j - M i ⟨0, hN⟩ else M i j) =
      (fun i j => if 1 ≤ j.val ∧ j.val < N then scale 2 (M_red i j) else M_red i j) := by
    funext i j
    by_cases hj : 1 ≤ j.val
    · have hlt : j.val < N := j.isLt
      simp only [hj, hlt, and_self, ↓reduceIte, M_red, M]
      ext k
      rw [coeff_sub, coeff_sub, coeff_sub, coeff_scale, coeff_scale, coeff_scale, coeff_sub]
      omega
    · simp [hj, M_red]
  have hfac := detPoly_factor_two_prefix M_red hN N hN (Nat.le_refl N)
  rw [hcomp, ← hsub, hmatch, hfac]
  exact polyDivBy_scale ((2 : Int) ^ (N - 1)) (detPoly M_red)

/-- REDUCED SEIDEL POLYNOMIAL THEOREM:
    If `S` is an `N × N` Seidel matrix, `a` is odd (`a = 2*t + 1`), `1 ≤ d ≤ N`,
    `Q` is monic of degree `d`, and `charPoly S = (X + a)^(N - d) * Q`,
    then there exists `R : IntPoly` with `HasLeadCoeffAt R d 2` and
    `compTwoSubOne Q = scale (2^(d - 1)) R`. -/
theorem seidel_reduced_poly_exists {N d : Nat} {a : Int} (hd : 1 ≤ d) (hdN : d ≤ N)
    (ha_odd : a % 2 = 1) (S : SeidelMatrix N) (Q : IntPoly) (hQ : IsMonicAt Q d)
    (hfac : charPoly S = (X + const a) ^ (N - d) * Q) :
    ∃ R : IntPoly, HasLeadCoeffAt R d 2 ∧ compTwoSubOne Q = scale ((2 : Int) ^ (d - 1)) R := by
  have hN : 1 ≤ N := by omega
  have hdivN := seidel_charPoly_shift_div_pow2 hN S
  rw [hfac] at hdivN
  unfold compTwoSubOne at hdivN
  rw [compose_mul, compose_pow] at hdivN
  -- Since a is odd, a = 2*t + 1, so (2y - 1) + a = 2*(y + t)
  let t : Int := (a - 1) / 2
  have ha_eq : a = 2 * t + 1 := by omega
  have hlin : compose (X + const a) (scale 2 X - 1) = scale 2 (X + const t) := by
    rw [compose_add, compose_X, compose_const]
    ext k
    rw [coeff_add, coeff_sub, coeff_scale, coeff_one, coeff_const, coeff_scale, coeff_add, coeff_const]
    split <;> omega
  rw [hlin, scale_pow, ← scale_mul_left] at hdivN
  -- Rewrite 2^(N-1) = 2^(N-d) * 2^(d-1)
  have hexp : N - 1 = (N - d) + (d - 1) := by omega
  rw [hexp, Int.pow_add] at hdivN
  have h2ne : (2 : Int) ^ (N - d) ≠ 0 := by
    have hpos : (0 : Int) < (2 : Int) ^ (N - d) := Int.pow_pos (by omega)
    omega
  have hdiv_d : PolyDivBy ((2 : Int) ^ (d - 1))
      ((X + const t) ^ (N - d) * compTwoSubOne Q) :=
    polyDivBy_scale_cancel h2ne hdivN
  -- Apply Gauss monic mod-2 cancellation to remove (X + t)^(N - d)
  have hdiv_Q : PolyDivBy ((2 : Int) ^ (d - 1)) (compTwoSubOne Q) :=
    gauss_monic_pow_dvd_pow2 (isMonicAt_X_add_const t) (N - d) (d - 1) hdiv_d
  rcases polyDivBy_iff_exists_scale.mp hdiv_Q with ⟨R, hR⟩
  have hleadQ2 := hasLeadCoeffAt_compTwoSubOne hQ
  rw [Int.one_mul, hR] at hleadQ2
  have h2d_pos : (0 : Int) < (2 : Int) ^ (d - 1) := Int.pow_pos (by omega)
  have h2d_ne : (2 : Int) ^ (d - 1) ≠ 0 := by omega
  have hpowd : (2 : Int) ^ d = (2 : Int) ^ (d - 1) * 2 := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv => lhs; rw [hd1]
    exact Int.pow_succ 2 (d - 1)
  have hRlead : HasLeadCoeffAt R d 2 := by
    constructor
    · have h1 := hleadQ2.1
      rw [coeff_scale, hpowd] at h1
      exact Int.eq_of_mul_eq_mul_left h2d_ne h1
    · intro i hi
      have h2 := hleadQ2.2 i hi
      rw [coeff_scale] at h2
      have h0 : (2 : Int) ^ (d - 1) * R.coeff i = (2 : Int) ^ (d - 1) * 0 := by
        rw [Int.mul_zero]; exact h2
      exact Int.eq_of_mul_eq_mul_left h2d_ne h0
  exact ⟨R, hRlead, hR⟩

/-! ## 3. Exact Trace & Frobenius Norm Identities for Seidel Matrices -/

theorem seidel_trace_zero {N : Nat} (S : SeidelMatrix N) :
    sumInt N (fun i => if h : i < N then S.entry ⟨i, h⟩ ⟨i, h⟩ else 0) = 0 := by
  apply sumInt_eq_zero
  intro i hi
  simp [hi, S.diag_zero]

theorem seidel_frobenius_norm {N : Nat} (S : SeidelMatrix N) :
    sumInt N (fun i => sumInt N (fun j =>
      if hi : i < N then if hj : j < N then
        S.entry ⟨i, hi⟩ ⟨j, hj⟩ * S.entry ⟨i, hi⟩ ⟨j, hj⟩
      else 0 else 0)) = (N : Int) * ((N : Int) - 1) := by
  have hrow : ∀ i : Nat, i < N →
      sumInt N (fun j =>
        if hi : i < N then if hj : j < N then
          S.entry ⟨i, hi⟩ ⟨j, hj⟩ * S.entry ⟨i, hi⟩ ⟨j, hj⟩
        else 0 else 0) = (N : Int) - 1 := by
    intro i hi
    have hinner : ∀ k : Nat, k ≤ N →
        sumInt k (fun j =>
          if hi : i < N then if hj : j < N then
            S.entry ⟨i, hi⟩ ⟨j, hj⟩ * S.entry ⟨i, hi⟩ ⟨j, hj⟩
          else 0 else 0) = (k : Int) - (if i < k then 1 else 0) := by
      intro k
      induction k with
      | zero => intro _; simp [sumInt]
      | succ k ihk =>
        intro hk
        rw [sumInt_succ, ihk (by omega)]
        have hkn : k < N := by omega
        simp only [hi, hkn, ↓reduceDIte]
        by_cases hik : i = k
        · subst hik
          have hdiag : S.entry ⟨i, hi⟩ ⟨i, hi⟩ = 0 := S.diag_zero ⟨i, hi⟩
          have h1 : ¬ i < i := by omega
          have h2 : i < i + 1 := by omega
          simp [hdiag, h1, h2]
        · have hne : (⟨i, hi⟩ : Fin N) ≠ ⟨k, hkn⟩ := fun h => hik (congrArg Fin.val h)
          have hsq : S.entry ⟨i, hi⟩ ⟨k, hkn⟩ * S.entry ⟨i, hi⟩ ⟨k, hkn⟩ = 1 := by
            rcases S.off_pm1 ⟨i, hi⟩ ⟨k, hkn⟩ hne with h1 | hm1
            · rw [h1]; rfl
            · rw [hm1]; rfl
          rw [hsq]
          by_cases hlt : i < k
          · have hlt2 : i < k + 1 := by omega
            simp only [hlt, hlt2, ↓reduceIte]; omega
          · have hlt2 : ¬ i < k + 1 := by omega
            simp only [hlt, hlt2, ↓reduceIte]; omega
    have hN := hinner N (Nat.le_refl N)
    rw [hN]
    split
    · rfl
    · omega
  have hsum : sumInt N (fun i => sumInt N (fun j =>
      if hi : i < N then if hj : j < N then
        S.entry ⟨i, hi⟩ ⟨j, hj⟩ * S.entry ⟨i, hi⟩ ⟨j, hj⟩
      else 0 else 0)) = sumInt N (fun _ => (N : Int) - 1) :=
    sumInt_congr (fun i hi => hrow i hi)
  rw [hsum]
  have hconst : ∀ k : Nat, ∀ c : Int, sumInt k (fun _ => c) = (k : Int) * c := by
    intro k c
    induction k with
    | zero => simp [sumInt]
    | succ k ihk =>
      rw [sumInt_succ, ihk]
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
  exact hconst N ((N : Int) - 1)

/-! ## 4. Exact Symbolic Characteristic Polynomial of `S_negJ N = I_N - J_N` -/

/-- Exact `N × N` Seidel matrix `I_N - J_N` (0 on diagonal, `-1` off-diagonal),
    whose Gram matrix `(N - 1) I_N + S_negJ N` is PSD of rank `N - 1`. -/
def seidelNegJ (N : Nat) : SeidelMatrix N where
  entry := fun i j => if i = j then 0 else -1
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  diag_zero := fun i => by simp
  off_pm1 := fun i j hij => Or.inr (by simp [hij])

/-- Determinant of a matrix whose columns `j ≥ 1` are `p` on diagonal and `0` elsewhere,
    and whose column `0` is identically `1`: equals `p^(n - 1)` for `n ≥ 1`. -/
theorem detPoly_col0_ones_diag {n : Nat} (p : IntPoly) :
    detPoly (fun (i j : Fin (n + 1)) =>
      if j.val = 0 then (1 : IntPoly) else if i = j then p else 0) = p ^ n := by
  induction n with
  | zero =>
    simp [detPoly, sumPoly, signInt, scale_one, pow_zero, zero_add, one_mul]
  | succ n ih =>
    -- Expand along col 0: for i = 0, minor is diag(p, ..., p); for i > 0, row 0 of minor is all 0!
    -- Show i = 0 contributes p^(n+1), and every i ≥ 1 contributes 0!
    have hdiag_det : ∀ m : Nat,
        detPoly (fun (i j : Fin m) => if i = j then p else 0) = p ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [detPoly]
        have hrest : sumPoly (m + 1) (fun i =>
            if h : i < m + 1 then
              scale (signInt i) ((if (⟨i, h⟩ : Fin (m + 1)) = ⟨0, by omega⟩ then p else 0) *
                detPoly (minor (fun r c => if r = c then p else 0) ⟨i, h⟩))
            else 0) =
            sumPoly 1 (fun i =>
              if h : i < m + 1 then
                scale (signInt i) ((if (⟨i, h⟩ : Fin (m + 1)) = ⟨0, by omega⟩ then p else 0) *
                  detPoly (minor (fun r c => if r = c then p else 0) ⟨i, h⟩))
              else 0) := by
          apply sumPoly_extend (by omega)
          intro i hi1 hi2
          have hne : (⟨i, hi2⟩ : Fin (m + 1)) ≠ ⟨0, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp only [hi2, ↓reduceDIte, hne, ↓reduceIte, zero_mul, scale_p_zero]
        rw [hrest, sumPoly_succ, sumPoly_zero, zero_add]
        simp only [Nat.zero_lt_succ, ↓reduceDIte, ↓reduceIte, signInt, scale_one]
        have hmin : minor (fun (r c : Fin (m + 1)) => if r = c then p else 0) ⟨0, by omega⟩ =
            (fun (r c : Fin m) => if r = c then p else 0) := by
          funext r c
          simp only [minor, skipIdx]
          have h0 : ¬ r.val < 0 := by omega
          simp only [h0, ↓reduceDIte]
          have hiff : ((⟨r.val + 1, by omega⟩ : Fin (m + 1)) = ⟨c.val + 1, by omega⟩) ↔ (r = c) := by
            constructor
            · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv; exact hv
            · intro h; subst h; rfl
          by_cases hrc : r = c
          · simp [hrc]
          · have hne : (⟨r.val + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨c.val + 1, by omega⟩ :=
              fun h => hrc (hiff.mp h)
            simp [hrc, hne]
        rw [hmin, ihm, pow_succ, mul_comm]
    -- Show a matrix with an all-zero row has detPoly = 0!
    have hzero_row : ∀ m : Nat, ∀ M : Fin m → Fin m → IntPoly,
        (∃ r0 : Fin m, ∀ c : Fin m, M r0 c = 0) → detPoly M = 0 := by
      intro m
      induction m with
      | zero => intro _ ⟨r0, _⟩; exact Fin.elim0 r0
      | succ m ihm =>
        intro M ⟨r0, hr0⟩
        simp only [detPoly]
        apply sumPoly_eq_zero
        intro i hi
        simp only [hi, ↓reduceDIte]
        by_cases hir : (⟨i, hi⟩ : Fin (m + 1)) = r0
        · rw [hir, hr0 ⟨0, by omega⟩, zero_mul, scale_p_zero]
        · have hne : i ≠ r0.val := fun h => hir (Fin.ext h)
          have hsub0 : ∃ r' : Fin m, ∀ c : Fin m, minor M ⟨i, hi⟩ r' c = 0 := by
            by_cases hlt : r0.val < i
            · refine ⟨⟨r0.val, by omega⟩, fun c => ?_⟩
              simp only [minor, skipIdx, hlt, ↓reduceDIte]
              exact hr0 ⟨c.val + 1, by omega⟩
            · refine ⟨⟨r0.val - 1, by omega⟩, fun c => ?_⟩
              have hnot : ¬ r0.val - 1 < i := by omega
              have heq : (⟨r0.val - 1 + 1, by omega⟩ : Fin (m + 1)) = r0 := Fin.ext (by simp; omega)
              simp only [minor, skipIdx, hnot, ↓reduceDIte, heq]
              exact hr0 ⟨c.val + 1, by omega⟩
          rw [ihm (minor M ⟨i, hi⟩) hsub0, mul_zero, scale_p_zero]
    -- Now only i = 0 survives in sumPoly (n + 2)!
    let M0 : Fin (n + 2) → Fin (n + 2) → IntPoly :=
      fun i j => if j.val = 0 then 1 else if i = j then p else 0
    have honly0 : detPoly M0 =
        sumPoly 1 (fun i =>
          if h : i < n + 2 then
            scale (signInt i) (M0 ⟨i, h⟩ ⟨0, by omega⟩ * detPoly (minor M0 ⟨i, h⟩))
          else 0) := by
      show sumPoly (n + 2) (fun i =>
        if h : i < n + 2 then
          scale (signInt i) (M0 ⟨i, h⟩ ⟨0, by omega⟩ * detPoly (minor M0 ⟨i, h⟩))
        else 0) = _
      apply sumPoly_extend (by omega)
      intro i hi1 hi2
      simp only [hi2, ↓reduceDIte]
      have hmin0 : detPoly (minor M0 ⟨i, hi2⟩) = 0 := by
        apply hzero_row (n + 1) (minor M0 ⟨i, hi2⟩)
        refine ⟨⟨0, by omega⟩, fun c => ?_⟩
        have h0lt : 0 < i := by omega
        simp only [minor, skipIdx, h0lt, ↓reduceDIte, M0]
        simp
      rw [hmin0, mul_zero, scale_p_zero]
    change detPoly M0 = p ^ (n + 1)
    rw [honly0, sumPoly_succ, sumPoly_zero, zero_add]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, signInt, scale_one, M0, ↓reduceIte, one_mul]
    have hmin_diag : minor M0 ⟨0, by omega⟩ = (fun (r c : Fin (n + 1)) => if r = c then p else 0) := by
      funext r c
      simp only [minor, skipIdx, M0]
      have h0 : ¬ r.val < 0 := by omega
      have hc0 : ¬ c.val + 1 = 0 := by omega
      simp only [h0, ↓reduceDIte, hc0, ↓reduceIte]
      have hiff : ((⟨r.val + 1, by omega⟩ : Fin (n + 2)) = ⟨c.val + 1, by omega⟩) ↔ (r = c) := by
        constructor
        · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv; exact hv
        · intro h; subst h; rfl
      by_cases hrc : r = c
      · simp [hrc]
      · have hne : (⟨r.val + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨c.val + 1, by omega⟩ :=
          fun h => hrc (hiff.mp h)
        simp [hrc, hne]
    rw [hmin_diag]
    exact hdiag_det (n + 1)

/-- Adding columns `1 .. k` onto column 0 preserves `detPoly`. -/
theorem detPoly_add_cols_to_col0 {N : Nat} (M : Fin N → Fin N → IntPoly) (hN : 1 ≤ N) :
    ∀ k : Nat, 1 ≤ k → k ≤ N →
      detPoly (updateCol M ⟨0, hN⟩ (fun i =>
        sumPoly k (fun j => if hj : j < N then M i ⟨j, hj⟩ else 0))) = detPoly M := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hk
    cases k with
    | zero =>
      apply detPoly_congr
      intro i j
      simp only [updateCol, sumPoly, zero_add]
      by_cases heq : j = ⟨0, hN⟩
      · subst heq
        have h0 : 0 < N := hN
        simp [h0]
      · simp [heq]
    | succ k' =>
      let Mprev := updateCol M ⟨0, hN⟩ (fun i =>
        sumPoly (k' + 1) (fun j => if hj : j < N then M i ⟨j, hj⟩ else 0))
      have hprev : detPoly Mprev = detPoly M := ih (by omega) (by omega)
      have hne : (⟨k' + 1, hk⟩ : Fin N) ≠ ⟨0, hN⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have hstep := detPoly_col_add_mul Mprev hne 1
      rw [hprev] at hstep
      rw [← hstep]
      apply detPoly_congr
      intro i j
      simp only [updateCol, Mprev, one_mul]
      by_cases hj0 : j = ⟨0, hN⟩
      · subst hj0
        have hklt : k' + 1 < N := hk
        simp only [↓reduceIte, hne, sumPoly_succ]
        congr 1
        split
        · rfl
        · omega
      · simp [hj0]

/-- Exact symbolic characteristic polynomial of `S_negJ (n + 1) = I_{n+1} - J_{n+1}`:
    `charPoly (seidelNegJ (n + 1)) = (X + const n) * (X - 1)^n` for EVERY `n : Nat`! -/
theorem charPoly_seidelNegJ (n : Nat) :
    charPoly (seidelNegJ (n + 1)) = (X + const (n : Int)) * (X - 1) ^ n := by
  let M : Fin (n + 1) → Fin (n + 1) → IntPoly :=
    fun i j => if i = j then X else 1
  have hchar : charPoly (seidelNegJ (n + 1)) = detPoly M := by
    unfold charPoly seidelNegJ
    apply detPoly_congr
    intro i j
    by_cases hij : i = j
    · simp [M, hij]
    · simp [M, hij, const_one]
  rw [hchar]
  -- Step 1: Add columns 1..n to column 0: col 0 becomes identically X + const n
  have h1 := detPoly_add_cols_to_col0 M (by omega) (n + 1) (by omega) (Nat.le_refl _)
  have hcol0 : ∀ i : Fin (n + 1),
      sumPoly (n + 1) (fun j => if hj : j < n + 1 then M i ⟨j, hj⟩ else 0) = X + const (n : Int) := by
    intro i
    have hgen : ∀ k : Nat, k ≤ n + 1 →
        sumPoly k (fun j => if hj : j < n + 1 then M i ⟨j, hj⟩ else 0) =
        if i.val < k then X + const ((k - 1 : Nat) : Int) else const (k : Int) := by
      intro k
      induction k with
      | zero => intro _; simp [sumPoly, const_zero]
      | succ k ihk =>
        intro hk
        rw [sumPoly_succ, ihk (by omega)]
        have hkn : k < n + 1 := by omega
        simp only [hkn, ↓reduceDIte, M]
        by_cases hik : i = ⟨k, hkn⟩
        · have hnot : ¬ k < k := by omega
          have hlt : k < k + 1 := by omega
          simp only [hik, ↓reduceIte, hnot, hlt]
          rw [add_comm, Nat.add_sub_cancel]
        · have hiv : i.val ≠ k := fun h => hik (Fin.ext h)
          by_cases hlt : i.val < k
          · have hlt2 : i.val < k + 1 := by omega
            simp only [hik, ↓reduceIte, hlt, hlt2]
            rw [add_assoc, ← const_one, ← const_add]
            congr 2; omega
          · have hlt2 : ¬ i.val < k + 1 := by omega
            simp only [hik, ↓reduceIte, hlt, hlt2]
            rw [← const_one, ← const_add]
            congr 1
    have hfin := hgen (n + 1) (Nat.le_refl _)
    simp only [i.isLt, ↓reduceIte, Nat.add_sub_cancel] at hfin
    exact hfin
  -- Step 2: Factor (X + const n) out of column 0
  let M1 : Fin (n + 1) → Fin (n + 1) → IntPoly :=
    fun i j => if j.val = 0 then (1 : IntPoly) else M i j
  have h2 : detPoly M = (X + const (n : Int)) * detPoly M1 := by
    rw [← h1]
    have hup : updateCol M ⟨0, by omega⟩ (fun i =>
        sumPoly (n + 1) (fun j => if hj : j < n + 1 then M i ⟨j, hj⟩ else 0)) =
        updateCol M1 ⟨0, by omega⟩ (fun i => (X + const (n : Int)) * M1 i ⟨0, by omega⟩) := by
      funext i j
      simp only [updateCol, M1]
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0
        simp [hcol0 i, mul_one]
      · have hjv : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
        simp only [hj0, hjv, ↓reduceIte]
    rw [hup, detPoly_col_scale]
  -- Step 3: Subtract col 0 from cols 1..n in M1
  have h3 := detPoly_sub_col0_prefix M1 (by omega) (n + 1) (Nat.le_refl _)
  have h4 : (fun (i j : Fin (n + 1)) =>
      if 1 ≤ j.val ∧ j.val < n + 1 then M1 i j - M1 i ⟨0, by omega⟩ else M1 i j) =
      (fun (i j : Fin (n + 1)) =>
        if j.val = 0 then (1 : IntPoly) else if i = j then X - 1 else 0) := by
    funext i j
    by_cases hj0 : j.val = 0
    · have hnot : ¬ (1 ≤ 0) := by omega
      simp only [hj0, hnot, false_and, ↓reduceIte, M1]
    · have hge : 1 ≤ j.val ∧ j.val < n + 1 := ⟨by omega, j.isLt⟩
      simp only [hge, and_self, ↓reduceIte, hj0, M1, M]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, sub_eq_add_neg, add_neg_cancel]
  rw [h2, ← h3, h4, detPoly_col0_ones_diag]

end EquiangularParity
