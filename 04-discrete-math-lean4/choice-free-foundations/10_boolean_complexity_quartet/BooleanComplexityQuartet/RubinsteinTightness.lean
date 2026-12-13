-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet.ComplexityMeasures

namespace BooleanComplexityQuartet

/-! ## Product Splitting & Walsh Tensor-Product Factorization -/

/-- Left prefix `BoolVec a` of `BoolVec (a + b)`. -/
def splitLeft {a b : Nat} (x : BoolVec (a + b)) : BoolVec a :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩

/-- Right suffix `BoolVec b` of `BoolVec (a + b)`. -/
def splitRight {a b : Nat} (x : BoolVec (a + b)) : BoolVec b :=
  fun j => x ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩

/-- Concatenation of `u : BoolVec a` and `v : BoolVec b`. -/
def joinVec {a b : Nat} (u : BoolVec a) (v : BoolVec b) : BoolVec (a + b) :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

@[simp] theorem splitLeft_joinVec {a b : Nat} (u : BoolVec a) (v : BoolVec b) :
    splitLeft (joinVec u v) = u := by
  funext i
  simp [splitLeft, joinVec, i.isLt]

@[simp] theorem splitRight_joinVec {a b : Nat} (u : BoolVec a) (v : BoolVec b) :
    splitRight (joinVec u v) = v := by
  funext j
  have hnot : ¬(a + j.val < a) := by omega
  simp only [splitRight, joinVec, hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; omega

@[simp] theorem joinVec_split {a b : Nat} (x : BoolVec (a + b)) :
    joinVec (splitLeft x) (splitRight x) = x := by
  funext ⟨i, hi⟩
  simp only [joinVec, splitLeft, splitRight]
  by_cases h : i < a
  · simp [h]
  · simp only [h, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega

theorem joinVec_oneVec {a b : Nat} :
    joinVec (oneVec (n := a)) (oneVec (n := b)) = oneVec := by
  funext i; simp [joinVec, oneVec]

theorem joinVec_consBit {a b : Nat} (c : Bool) (u : BoolVec a) (v : BoolVec b) :
    joinVec (consBit c u) v =
      (fun i : Fin ((a + 1) + b) =>
        consBit c (joinVec u v) ⟨i.val, by have := i.isLt; omega⟩) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [joinVec, consBit]
  | succ j =>
    simp only [joinVec, consBit]
    by_cases h : j < a
    · have h1 : j + 1 < a + 1 := by omega
      simp [h, h1]
    · have h1 : ¬(j + 1 < a + 1) := by omega
      simp only [h, h1, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

theorem sumCube_cast {n m : Nat} (h : n = m) (f : BoolVec m → Int) :
    sumCube (fun x : BoolVec n => f (fun i => x ⟨i.val, by omega⟩)) = sumCube f := by
  subst h
  apply sumCube_congr
  intro x; rfl

theorem chi_cast {n m : Nat} (h : n = m) (S x : BoolVec m) :
    chi (fun i : Fin n => S ⟨i.val, by omega⟩) (fun i : Fin n => x ⟨i.val, by omega⟩) = chi S x := by
  subst h; rfl

/-- Fubini product splitting of `sumCube` over `BoolVec (a + b)`. -/
theorem sumCube_join : (a : Nat) → {b : Nat} → (f : BoolVec (a + b) → Int) →
    sumCube f = sumCube (fun u : BoolVec a => sumCube (fun v : BoolVec b => f (joinVec u v)))
  | 0, b, f => by
    have h0 : 0 + b = b := Nat.zero_add b
    have hc := sumCube_cast h0.symm f
    rw [← hc]
    simp only [sumCube]
    apply sumCube_congr
    intro v
    congr 1
  | a + 1, b, f => by
    have hdim : (a + 1) + b = (a + b) + 1 := by omega
    rw [← sumCube_cast hdim.symm f]
    simp only [sumCube]
    let f0 : BoolVec (a + b) → Int := fun w => f (fun i => consBit false w ⟨i.val, by omega⟩)
    let f1 : BoolVec (a + b) → Int := fun w => f (fun i => consBit true w ⟨i.val, by omega⟩)
    have ih0 := sumCube_join a f0
    have ih1 := sumCube_join a f1
    change sumCube f0 + sumCube f1 = _
    rw [ih0, ih1]
    congr 1
    · apply sumCube_congr; intro u; apply sumCube_congr; intro v
      simp only [f0]; congr 1; exact (joinVec_consBit false u v).symm
    · apply sumCube_congr; intro u; apply sumCube_congr; intro v
      simp only [f1]; congr 1; exact (joinVec_consBit true u v).symm

/-- Factorization of Walsh characters on concatenated vectors. -/
theorem chi_join : (a : Nat) → {b : Nat} → (S u : BoolVec a) → (T v : BoolVec b) →
    chi (joinVec S T) (joinVec u v) = chi S u * chi T v
  | 0, b, S, u, T, v => by
    have h0 : 0 + b = b := Nat.zero_add b
    have hc := chi_cast h0.symm (joinVec S T) (joinVec u v)
    rw [← hc]
    have hL : (fun i : Fin b => joinVec S T ⟨i.val, by omega⟩) = T := by
      funext i
      have hnot : ¬(i.val < 0) := by omega
      simp only [joinVec, hnot, ↓reduceDIte]
      congr 1
    have hR : (fun i : Fin b => joinVec u v ⟨i.val, by omega⟩) = v := by
      funext i
      have hnot : ¬(i.val < 0) := by omega
      simp only [joinVec, hnot, ↓reduceDIte]
      congr 1
    rw [hL, hR]
    simp [chi]
  | a + 1, b, S, u, T, v => by
    have hdim : (a + 1) + b = (a + b) + 1 := by omega
    rw [← chi_cast hdim.symm (joinVec S T) (joinVec u v)]
    have hS : (fun i : Fin ((a + b) + 1) => joinVec S T ⟨i.val, by omega⟩) =
        consBit (headBit S) (joinVec (tailBits S) T) := by
      funext ⟨i, hi⟩
      cases i with
      | zero => simp [joinVec, consBit, headBit]
      | succ j =>
        simp only [joinVec, consBit, tailBits]
        by_cases h : j < a
        · have h1 : j + 1 < a + 1 := by omega
          simp [h, h1]
        · have h1 : ¬(j + 1 < a + 1) := by omega
          simp only [h, h1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
    have hu : (fun i : Fin ((a + b) + 1) => joinVec u v ⟨i.val, by omega⟩) =
        consBit (headBit u) (joinVec (tailBits u) v) := by
      funext ⟨i, hi⟩
      cases i with
      | zero => simp [joinVec, consBit, headBit]
      | succ j =>
        simp only [joinVec, consBit, tailBits]
        by_cases h : j < a
        · have h1 : j + 1 < a + 1 := by omega
          simp [h, h1]
        · have h1 : ¬(j + 1 < a + 1) := by omega
          simp only [h, h1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
    rw [hS, hu, chi_consBit, chi_join a (tailBits S) (tailBits u) T v]
    change (if headBit S && headBit u then (-1 : Int) else 1) *
        (chi (tailBits S) (tailBits u) * chi T v) =
      ((if headBit S && headBit u then (-1 : Int) else 1) * chi (tailBits S) (tailBits u)) * chi T v
    exact (Int.mul_assoc _ _ _).symm

/-- Exact Walsh Tensor-Product Factorization Theorem (ALL `a, b : Nat`). -/
theorem walsh_tensor_product {a b : Nat} (f : BoolVec a → Int) (g : BoolVec b → Int)
    (S : BoolVec a) (T : BoolVec b) :
    walsh (fun x : BoolVec (a + b) => f (splitLeft x) * g (splitRight x)) (joinVec S T) =
      walsh f S * walsh g T := by
  unfold walsh
  rw [sumCube_join a]
  have hinner : ∀ u : BoolVec a,
      sumCube (fun v : BoolVec b =>
        f (splitLeft (joinVec u v)) * g (splitRight (joinVec u v)) * chi (joinVec S T) (joinVec u v)) =
      (f u * chi S u) * sumCube (fun v : BoolVec b => g v * chi T v) := by
    intro u
    rw [← sumCube_mul_left]
    apply sumCube_congr
    intro v
    rw [splitLeft_joinVec, splitRight_joinVec, chi_join a S u T v]
    ac_rfl
  rw [sumCube_congr hinner, sumCube_mul_right]

/-! ## Rubinstein / Tribes-of-ANDs Boolean Function on `n = k²` Variables -/

/-- Exact indicator: `0` if all `k` bits are `true`, `1` otherwise. -/
def notAllTrue {k : Nat} (y : BoolVec k) : Int :=
  if allFin y then 0 else 1

theorem allFin_eq_true_iff_oneVec {k : Nat} (y : BoolVec k) :
    allFin y = true ↔ y = oneVec := by
  rw [allFin_eq_true_iff]
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]; rfl

/-- Product of `notAllTrue` across `m` disjoint blocks of size `k` (`k * m` variables total,
    since `k * (m + 1) = k * m + k` definitionally in Lean 4!). -/
def tribesNot (k : Nat) : (m : Nat) → BoolVec (k * m) → Int
  | 0, _ => 1
  | m + 1, x => tribesNot k m (splitLeft x) * notAllTrue (splitRight x)

theorem tribesNot_zero_or_one (k : Nat) : (m : Nat) → (x : BoolVec (k * m)) →
    tribesNot k m x = 0 ∨ tribesNot k m x = 1
  | 0, _ => Or.inr rfl
  | m + 1, x => by
    simp only [tribesNot]
    rcases tribesNot_zero_or_one k m (splitLeft x) with h1 | h1
    · rw [h1, Int.zero_mul]; exact Or.inl rfl
    · rw [h1, Int.one_mul]
      unfold notAllTrue
      by_cases h : allFin (splitRight x) = true <;> simp [h]

theorem idx_in_grid {k m : Nat} (r : Fin m) (c : Fin k) : k * r.val + c.val < k * m := by
  have hr : r.val + 1 ≤ m := r.isLt
  have h1 : k * (r.val + 1) ≤ k * m := Nat.mul_le_mul_left k hr
  rw [Nat.mul_succ] at h1
  have hc := c.isLt
  omega

/-- Exact characterization: `tribesNot k m x = 1` iff every block `r < m` has a `false` bit. -/
theorem tribesNot_eq_one_iff (k : Nat) : (m : Nat) → (x : BoolVec (k * m)) →
    (tribesNot k m x = 1 ↔ ∀ r : Fin m, ∃ c : Fin k, x ⟨k * r.val + c.val, idx_in_grid r c⟩ = false)
  | 0, _ => ⟨fun _ r => Fin.elim0 r, fun _ => rfl⟩
  | m + 1, x => by
    simp only [tribesNot]
    have h01 := tribesNot_zero_or_one k m (splitLeft x)
    have hnot_iff : notAllTrue (splitRight x) = 1 ↔ ∃ c : Fin k, splitRight x c = false := by
      unfold notAllTrue
      by_cases hall : allFin (splitRight x) = true
      · simp only [hall, ↓reduceIte]
        constructor
        · intro h; omega
        · rintro ⟨c, hc⟩
          have ht := (allFin_eq_true_iff _).mp hall c
          rw [ht] at hc; cases hc
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _
          have hany : anyFin (fun c => !(splitRight x c)) = true := by
            cases h0 : anyFin (fun c => !(splitRight x c))
            · exfalso; apply hall
              rw [allFin_eq_true_iff]
              intro c
              cases hc : splitRight x c
              · exfalso
                have ht : anyFin (fun j => !(splitRight x j)) = true :=
                  (anyFin_eq_true_iff _).mpr ⟨c, by simp [hc]⟩
                rw [h0] at ht; cases ht
              · rfl
            · rfl
          rcases (anyFin_eq_true_iff _).mp hany with ⟨c, hc⟩
          exact ⟨c, by cases h : splitRight x c <;> simp_all⟩
        · intro _; trivial
    constructor
    · intro h1
      have hprod : tribesNot k m (splitLeft x) = 1 ∧ notAllTrue (splitRight x) = 1 := by
        rcases h01 with hl | hl
        · rw [hl, Int.zero_mul] at h1; omega
        · rw [hl, Int.one_mul] at h1; exact ⟨hl, h1⟩
      intro ⟨r, hr⟩
      by_cases hrm : r < m
      · rcases (tribesNot_eq_one_iff k m (splitLeft x)).mp hprod.1 ⟨r, hrm⟩ with ⟨c, hc⟩
        exact ⟨c, hc⟩
      · have hreq : r = m := by omega
        subst hreq
        rcases hnot_iff.mp hprod.2 with ⟨c, hc⟩
        exact ⟨c, hc⟩
    · intro hall
      have hl : tribesNot k m (splitLeft x) = 1 := by
        rw [tribesNot_eq_one_iff k m (splitLeft x)]
        intro ⟨r, hr⟩
        exact hall ⟨r, Nat.lt_succ_of_lt hr⟩
      have hr : notAllTrue (splitRight x) = 1 := by
        rw [hnot_iff]
        exact hall ⟨m, Nat.lt_succ_self m⟩
      rw [hl, hr]; rfl

theorem tribesNot_eq_zero_iff (k : Nat) : (m : Nat) → (x : BoolVec (k * m)) →
    (tribesNot k m x = 0 ↔ ∃ r : Fin m, ∀ c : Fin k, x ⟨k * r.val + c.val, idx_in_grid r c⟩ = true)
  | 0, _ => ⟨fun h => by simp [tribesNot] at h, fun ⟨r, _⟩ => Fin.elim0 r⟩
  | m + 1, x => by
    simp only [tribesNot]
    constructor
    · intro h0
      rcases Int.mul_eq_zero.mp h0 with hl | hr
      · rcases (tribesNot_eq_zero_iff k m (splitLeft x)).mp hl with ⟨r, hr'⟩
        exact ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, hr'⟩
      · unfold notAllTrue at hr
        have hall : allFin (splitRight x) = true := by
          by_cases h : allFin (splitRight x) = true
          · exact h
          · simp [h] at hr
        exact ⟨⟨m, Nat.lt_succ_self m⟩, fun c => (allFin_eq_true_iff _).mp hall c⟩
    · rintro ⟨⟨r, hr⟩, hc⟩
      by_cases hrm : r < m
      · have hl : tribesNot k m (splitLeft x) = 0 :=
          (tribesNot_eq_zero_iff k m (splitLeft x)).mpr ⟨⟨r, hrm⟩, hc⟩
        rw [hl, Int.zero_mul]
      · have hreq : r = m := by omega
        subst hreq
        have hall : allFin (splitRight x) = true := (allFin_eq_true_iff _).mpr hc
        unfold notAllTrue
        rw [hall]; simp

/-- Rubinstein / Tribes-of-ANDs Boolean function on `n = k * k` variables (`{±1}`-valued):
    `+1` if some block of `k` variables is all-`true`, `-1` otherwise. -/
def rubinstein (k : Nat) (x : BoolVec (k * k)) : Int :=
  1 - 2 * tribesNot k k x

theorem rubinstein_isBoolean (k : Nat) : IsBooleanPM (rubinstein k) := by
  intro x
  unfold rubinstein
  rcases tribesNot_zero_or_one k k x with h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Exact Top Walsh Coefficient & Degree `deg(rubinstein k) = k²` (ALL `k ≥ 1`) -/

theorem chi_oneVec_oneVec : (k : Nat) → chi (oneVec (n := k)) oneVec = (-1 : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [chi, headBit_oneVec, tailBits_oneVec, Bool.and_self, ↓reduceIte,
      chi_oneVec_oneVec k, Int.pow_succ]
    exact Int.mul_comm _ _

theorem walsh_notAllTrue_oneVec {k : Nat} (hk : 1 ≤ k) :
    walsh (notAllTrue (k := k)) oneVec = -((-1 : Int) ^ k) := by
  have hrep : ∀ y : BoolVec k, notAllTrue y = 1 - (if y = oneVec then 1 else 0) := by
    intro y
    unfold notAllTrue
    by_cases hy : y = oneVec
    · have hall : allFin y = true := (allFin_eq_true_iff_oneVec y).mpr hy
      rw [hall, hy]; simp
    · have hall : allFin y = false := by
        cases h0 : allFin y
        · rfl
        · exact absurd ((allFin_eq_true_iff_oneVec y).mp h0) hy
      simp [hy, hall]
  rw [walsh_congr hrep oneVec, walsh_sub, walsh_const]
  have hne : (oneVec (n := k)) ≠ zeroVec := by
    intro hz
    have := congrFun hz ⟨0, by omega⟩
    simp [oneVec, zeroVec] at this
  simp only [hne, ↓reduceIte]
  unfold walsh
  have hdelta : sumCube (fun y : BoolVec k => (if y = oneVec then (1 : Int) else 0) * chi oneVec y) =
      chi (oneVec (n := k)) oneVec := by
    have hc : ∀ y : BoolVec k, (if y = oneVec then (1 : Int) else 0) * chi oneVec y =
        if y = oneVec then chi oneVec y else 0 := by
      intro y; by_cases h : y = oneVec <;> simp [h]
    rw [sumCube_congr hc, sumCube_ite_eq oneVec (fun y => chi oneVec y)]
  rw [hdelta, chi_oneVec_oneVec k]
  omega

theorem walsh_tribesNot_oneVec (k : Nat) (hk : 1 ≤ k) : (m : Nat) →
    walsh (tribesNot k m) oneVec = (-((-1 : Int) ^ k)) ^ m
  | 0 => by
    simp [walsh, tribesNot, sumCube, chi]
  | m + 1 => by
    have hsplit : walsh (tribesNot k (m + 1)) (joinVec (oneVec (n := k * m)) (oneVec (n := k))) =
        walsh (tribesNot k m) oneVec * walsh (notAllTrue (k := k)) oneVec :=
      walsh_tensor_product (tribesNot k m) (notAllTrue (k := k)) oneVec oneVec
    rw [joinVec_oneVec] at hsplit
    rw [hsplit, walsh_tribesNot_oneVec k hk m, walsh_notAllTrue_oneVec hk, Int.pow_succ]

theorem neg_neg_one_pow_self (k : Nat) : (-((-1 : Int) ^ k)) ^ k = 1 := by
  have heven_odd : ∀ m : Nat, (-1 : Int) ^ (2 * m) = 1 ∧ (-1 : Int) ^ (2 * m + 1) = -1 := by
    intro m
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have he : (-1 : Int) ^ (2 * (m + 1)) = 1 := by
        rw [h1, Int.pow_succ, ih.2]; rfl
      have ho : (-1 : Int) ^ (2 * (m + 1) + 1) = -1 := by
        rw [Int.pow_succ, he]; rfl
      exact ⟨he, ho⟩
  have hmod : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hmod with hk | hk
  · rw [hk, (heven_odd (k / 2)).1]
    exact (heven_odd (k / 2)).1
  · rw [hk, (heven_odd (k / 2)).2]
    have h1 : (-(-1 : Int)) = 1 := rfl
    rw [h1]
    have hone : ∀ m : Nat, (1 : Int) ^ m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Int.pow_succ, ih]; rfl
    exact hone _

/-- Exact Top Walsh Coefficient of Rubinstein's Function (ALL `k ≥ 1`): `f̂_k(1) = -2`. -/
theorem rubinstein_walsh_oneVec {k : Nat} (hk : 1 ≤ k) :
    walsh (rubinstein k) oneVec = -2 := by
  unfold rubinstein
  rw [walsh_sub, walsh_const, walsh_mul_left, walsh_tribesNot_oneVec k hk k, neg_neg_one_pow_self k]
  have hne : (oneVec (n := k * k)) ≠ zeroVec := by
    have hk2 : 0 < k * k := Nat.mul_pos (by omega) (by omega)
    intro hz
    have := congrFun hz ⟨0, hk2⟩
    simp [oneVec, zeroVec] at this
  simp [hne]

/-- Exact Fourier Degree of Rubinstein's Function (ALL `k ≥ 1`): `deg(f_k) = k²`. -/
theorem rubinstein_fourierDeg_eq_sq {k : Nat} (hk : 1 ≤ k) :
    fourierDeg (rubinstein k) = k * k := by
  have hge : k * k ≤ fourierDeg (rubinstein k) := by
    have hnz : walsh (rubinstein k) oneVec ≠ 0 := by
      rw [rubinstein_walsh_oneVec hk]; omega
    have hw := weight_le_fourierDeg_of_ne_zero hnz
    rwa [weight_oneVec] at hw
  have hle : fourierDeg (rubinstein k) ≤ k * k := fourierDeg_le_n (rubinstein k)
  omega

/-! ## Exact Sensitivity, Block Sensitivity & Certificate Complexity (`s = bs = C = k`) -/

/-- Witness input `xStar k`: block `0` is all-`true`, all blocks `r ≥ 1` are all-`false`. -/
def xStar (k : Nat) : BoolVec (k * k) :=
  fun i => decide (i.val < k)

theorem rubinstein_xStar {k : Nat} (hk : 1 ≤ k) :
    rubinstein k (xStar k) = 1 := by
  unfold rubinstein
  have h0 : tribesNot k k (xStar k) = 0 := by
    rw [tribesNot_eq_zero_iff]
    refine ⟨⟨0, by omega⟩, fun c => ?_⟩
    simp [xStar, c.isLt]
  rw [h0]; rfl

theorem rubinstein_flip_xStar {k : Nat} (hk : 1 ≤ k) (j : Fin k) :
    rubinstein k (flipBit ⟨j.val, by
      have hle : k ≤ k * k := by
        have := Nat.mul_le_mul_left k hk; simpa using this
      omega⟩ (xStar k)) = -1 := by
  unfold rubinstein
  have h1 : tribesNot k k (flipBit ⟨j.val, by
      have hle : k ≤ k * k := by
        have := Nat.mul_le_mul_left k hk; simpa using this
      omega⟩ (xStar k)) = 1 := by
    rw [tribesNot_eq_one_iff]
    intro ⟨r, hr⟩
    cases r with
    | zero =>
      refine ⟨j, ?_⟩
      have heq : (⟨k * 0 + j.val, idx_in_grid ⟨0, hr⟩ j⟩ : Fin (k * k)) =
        ⟨j.val, by
          have hle : k ≤ k * k := by
            have := Nat.mul_le_mul_left k hk; simpa using this
          omega⟩ := by
        apply Fin.ext; simp
      simp only [flipBit, heq, ↓reduceIte, xStar]
      have hlt : j.val < k := j.isLt
      simp [hlt]
    | succ r' =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      have hge : k ≤ k * (r' + 1) := by
        have := Nat.mul_le_mul_left k (Nat.succ_le_succ (Nat.zero_le r')); simpa using this
      have hne : (⟨k * (r' + 1) + 0, idx_in_grid ⟨r' + 1, hr⟩ ⟨0, by omega⟩⟩ : Fin (k * k)) ≠
        ⟨j.val, by
          have hle : k ≤ k * k := by
            have := Nat.mul_le_mul_left k hk; simpa using this
          omega⟩ := by
        intro h
        have hv : k * (r' + 1) + 0 = j.val := congrArg Fin.val h
        have hj := j.isLt
        omega
      have hnotlt : ¬(k * (r' + 1) + 0 < k) := by omega
      simp only [flipBit, hne, ↓reduceIte, xStar, hnotlt, decide_false]
  rw [h1]; rfl

theorem countFin_ge_prefix : {n : Nat} → (k : Nat) → (hk : k ≤ n) → (p : Fin n → Bool) →
    (∀ j : Fin k, p ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = true) →
    k ≤ countFin p
  | _, 0, _, _, _ => Nat.zero_le _
  | 0, k + 1, hk, _, _ => by omega
  | n + 1, k + 1, hk, p, hall => by
    simp only [countFin]
    have h0 : p ⟨0, Nat.zero_lt_succ n⟩ = true := hall ⟨0, Nat.zero_lt_succ k⟩
    have ih := countFin_ge_prefix k (by omega)
      (fun i : Fin n => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun j : Fin k => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    rw [h0]
    simp only [↓reduceIte]
    omega

theorem rubinstein_maxSens_ge_k {k : Nat} (hk : 1 ≤ k) :
    k ≤ maxSens (rubinstein k) := by
  have hk_le : k ≤ k * k := by
    have := Nat.mul_le_mul_left k hk; simpa using this
  have hs : k ≤ sensAt (rubinstein k) (xStar k) := by
    unfold sensAt
    apply countFin_ge_prefix k hk_le
    intro j
    have h1 := rubinstein_xStar hk
    have h2 := rubinstein_flip_xStar hk j
    have hne : rubinstein k (xStar k) ≠
        rubinstein k (flipBit ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_le⟩ (xStar k)) := by
      rw [h1, h2]; omega
    simp [hne]
  exact Nat.le_trans hs (sensAt_le_maxSens (rubinstein k) (xStar k))

theorem weight_eq_countFin : {n : Nat} → (M : BoolVec n) → weight M = countFin M
  | 0, _ => rfl
  | _ + 1, M => by
    simp only [weight, countFin, headBit]
    rw [weight_eq_countFin (tailBits M)]
    rfl

theorem weight_blockMask (k m : Nat) (r : Fin m) :
    weight (fun i : Fin (k * m) => decide (k * r.val ≤ i.val ∧ i.val < k * (r.val + 1))) = k := by
  rw [weight_eq_countFin]
  have hinter : ∀ (N a len : Nat), a + len ≤ N →
      countFin (fun i : Fin N => decide (a ≤ i.val ∧ i.val < a + len)) = len := by
    intro N
    induction N with
    | zero => intro a len h; simp only [countFin]; omega
    | succ N ih =>
      intro a len h
      simp only [countFin]
      cases a with
      | zero =>
        cases len with
        | zero =>
          simp only [Nat.add_zero]
          have htl : countFin (fun i : Fin N => decide (0 ≤ i.val + 1 ∧ i.val + 1 < 0)) = 0 := by
            rw [countFin_eq_zero_iff]; intro i; simp
          simp only [Nat.lt_irrefl, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, htl]
        | succ len' =>
          have htl : (fun i : Fin N => decide (0 ≤ i.val + 1 ∧ i.val + 1 < 0 + (len' + 1))) =
              (fun i : Fin N => decide (0 ≤ i.val ∧ i.val < 0 + len')) := by
            funext i
            by_cases hi : i.val < len'
            · have h1 : 0 ≤ i.val + 1 ∧ i.val + 1 < 0 + (len' + 1) := ⟨Nat.zero_le _, by omega⟩
              have h2 : 0 ≤ i.val ∧ i.val < 0 + len' := ⟨Nat.zero_le _, by omega⟩
              simp only [h1, h2]
            · have h1 : ¬(0 ≤ i.val + 1 ∧ i.val + 1 < 0 + (len' + 1)) := fun ⟨_, hb⟩ => by omega
              have h2 : ¬(0 ≤ i.val ∧ i.val < 0 + len') := fun ⟨_, hb⟩ => by omega
              simp only [h1, h2, decide_false]
          rw [htl, ih 0 len' (by omega)]
          simp; omega
      | succ a' =>
        have htl : (fun i : Fin N => decide (a' + 1 ≤ i.val + 1 ∧ i.val + 1 < a' + 1 + len)) =
            (fun i : Fin N => decide (a' ≤ i.val ∧ i.val < a' + len)) := by
          funext i
          by_cases h1 : a' ≤ i.val ∧ i.val < a' + len
          · have h2 : a' + 1 ≤ i.val + 1 ∧ i.val + 1 < a' + 1 + len := ⟨by omega, by omega⟩
            simp only [h1, h2]
          · have h2 : ¬(a' + 1 ≤ i.val + 1 ∧ i.val + 1 < a' + 1 + len) := fun ⟨ha, hb⟩ => h1 ⟨by omega, by omega⟩
            simp only [h1, h2, decide_false]
        rw [htl, ih a' len (by omega)]
        simp
  have hle : k * r.val + k ≤ k * m := by
    have h1 := Nat.mul_le_mul_left k r.isLt
    rw [Nat.mul_succ] at h1; exact h1
  have heq : (fun i : Fin (k * m) => decide (k * r.val ≤ i.val ∧ i.val < k * (r.val + 1))) =
      (fun i : Fin (k * m) => decide (k * r.val ≤ i.val ∧ i.val < k * r.val + k)) := by
    funext i; rw [Nat.mul_succ]
  rw [heq]
  exact hinter (k * m) (k * r.val) k hle

/-- Constructive extractor of the first `false` coordinate in a `BoolVec k`. -/
def firstFalseIdx : {k : Nat} → BoolVec k → Nat
  | 0, _ => 0
  | _ + 1, y => if headBit y = false then 0 else 1 + firstFalseIdx (tailBits y)

theorem firstFalseIdx_spec : {k : Nat} → (y : BoolVec k) → (∃ c : Fin k, y c = false) →
    ∃ h : firstFalseIdx y < k, y ⟨firstFalseIdx y, h⟩ = false
  | 0, _, ⟨c, _⟩ => Fin.elim0 c
  | k + 1, y, ⟨⟨i, hi⟩, hfalse⟩ => by
    by_cases hhd : headBit y = false
    · have hidx0 : firstFalseIdx y = 0 := by simp [firstFalseIdx, hhd]
      refine ⟨by omega, ?_⟩
      have hfin : (⟨firstFalseIdx y, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := by
        apply Fin.ext; exact hidx0
      rw [hfin]; exact hhd
    · have hht : headBit y = true := by cases h0 : headBit y <;> simp_all
      have hidx_succ : firstFalseIdx y = 1 + firstFalseIdx (tailBits y) := by simp [firstFalseIdx, hht]
      cases i with
      | zero =>
        change headBit y = false at hfalse
        rw [hht] at hfalse; cases hfalse
      | succ j =>
        rcases firstFalseIdx_spec (tailBits y) ⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, hfalse⟩ with ⟨hlt, hval⟩
        refine ⟨by omega, ?_⟩
        have hfin : (⟨firstFalseIdx y, by omega⟩ : Fin (k + 1)) =
            ⟨firstFalseIdx (tailBits y) + 1, Nat.succ_lt_succ hlt⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hfin]
        exact hval

theorem weight_join : (a : Nat) → {b : Nat} → (M : BoolVec (a + b)) →
    weight M = weight (splitLeft M) + weight (splitRight M)
  | 0, b, M => by
    have h0 : 0 + b = b := Nat.zero_add b
    have hcast : ∀ {p q : Nat} (h : p = q) (v : BoolVec q),
        weight (fun i : Fin p => v ⟨i.val, by omega⟩) = weight v := by
      intro p q h v; subst h; rfl
    rw [← hcast h0.symm M]
    simp only [weight, Nat.zero_add]
    congr 1
    funext i; simp only [splitRight]
    congr 1; apply Fin.ext; dsimp only; omega
  | a + 1, b, M => by
    have hdim : (a + 1) + b = (a + b) + 1 := by omega
    have hcast : ∀ {p q : Nat} (h : p = q) (v : BoolVec q),
        weight (fun i : Fin p => v ⟨i.val, by omega⟩) = weight v := by
      intro p q h v; subst h; rfl
    rw [← hcast hdim.symm M]
    simp only [weight]
    have htail := weight_join a (fun i : Fin (a + b) => M ⟨i.val + 1, by omega⟩)
    have htl_eq : tailBits (fun i : Fin ((a + b) + 1) => M ⟨i.val, by omega⟩) =
        (fun i : Fin (a + b) => M ⟨i.val + 1, by omega⟩) := by
      funext i; rfl
    rw [htl_eq, htail]
    have hhd_eq : headBit (fun i : Fin ((a + b) + 1) => M ⟨i.val, by omega⟩) =
        headBit (splitLeft M) := rfl
    have hsl : tailBits (splitLeft M) = splitLeft (fun i : Fin (a + b) => M ⟨i.val + 1, by omega⟩) := by
      funext i; rfl
    have hsr : splitRight M = splitRight (fun i : Fin (a + b) => M ⟨i.val + 1, by omega⟩) := by
      funext j; simp only [splitRight]; congr 1; apply Fin.ext; dsimp only; omega
    rw [hhd_eq, ← hsl, ← hsr]
    omega

/-- Choice-free proof of `a < b * c → a / b < c`. -/
theorem div_lt_of_lt_mul_c {a b c : Nat} (h : a < b * c) : a / b < c := by
  cases b with
  | zero =>
    rw [Nat.zero_mul] at h
    exact False.elim (Nat.not_lt_zero a h)
  | succ b' =>
    by_cases hlt : a / (b' + 1) < c
    · exact hlt
    · exfalso
      have hge : c ≤ a / (b' + 1) := Nat.le_of_not_lt hlt
      have hmul : (b' + 1) * c ≤ (b' + 1) * (a / (b' + 1)) := Nat.mul_le_mul_left (b' + 1) hge
      have hmod := Nat.div_add_mod a (b' + 1)
      omega

/-- Weight of a mask selecting one coordinate per block across `m` blocks of size `k`. -/
theorem weight_onePerBlock (k : Nat) (hk : 1 ≤ k) : (m : Nat) → (sel : Fin m → Fin k) →
    weight (fun i : Fin (k * m) =>
      decide (i.val % k = (sel ⟨i.val / k, div_lt_of_lt_mul_c i.isLt⟩).val)) = m
  | 0, _ => rfl
  | m + 1, sel => by
    let M : BoolVec (k * (m + 1)) := fun i =>
      decide (i.val % k = (sel ⟨i.val / k, div_lt_of_lt_mul_c i.isLt⟩).val)
    change weight M = m + 1
    rw [weight_join (k * m) M]
    have hL : splitLeft M =
        (fun i : Fin (k * m) =>
          decide (i.val % k = (sel ⟨i.val / k, Nat.lt_succ_of_lt (div_lt_of_lt_mul_c i.isLt)⟩).val)) := by
      funext i; rfl
    have hR : splitRight M = singletonVec (sel ⟨m, Nat.lt_succ_self m⟩) := by
      funext j
      change decide ((k * m + j.val) % k =
        (sel ⟨(k * m + j.val) / k, div_lt_of_lt_mul_c (Nat.add_lt_add_left j.isLt (k * m))⟩).val) =
        decide (j = sel ⟨m, Nat.lt_succ_self m⟩)
      have hmod : (k * m + j.val) % k = j.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hdiv : (k * m + j.val) / k = m := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hfin : (⟨(k * m + j.val) / k, div_lt_of_lt_mul_c (Nat.add_lt_add_left j.isLt (k * m))⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; exact hdiv
      rw [hmod, hfin]
      by_cases h : j = sel ⟨m, Nat.lt_succ_self m⟩
      · subst h; simp
      · have hne : j.val ≠ (sel ⟨m, Nat.lt_succ_self m⟩).val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    rw [hL, hR, weight_singletonVec]
    have ih := weight_onePerBlock k hk m (fun r : Fin m => sel ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
    rw [ih]

/-- Exact Certificate Complexity Upper Bound (ALL `k ≥ 1`): `C(rubinstein k) ≤ k`. -/
theorem rubinstein_certComplexity_le_k {k : Nat} (hk : 1 ≤ k) :
    certComplexity (rubinstein k) ≤ k := by
  apply maxCube_le
  intro x
  rcases tribesNot_zero_or_one k k x with h0 | h1
  · -- Case 1: some block `r` is all-`true`; certify those `k` bits!
    rcases (tribesNot_eq_zero_iff k k x).mp h0 with ⟨r, hr_all⟩
    let M : BoolVec (k * k) := fun i => decide (k * r.val ≤ i.val ∧ i.val < k * (r.val + 1))
    have hcert : IsCert (rubinstein k) x M := by
      intro y hagree
      unfold rubinstein
      rw [h0]
      have hy0 : tribesNot k k y = 0 := by
        rw [tribesNot_eq_zero_iff]
        refine ⟨r, fun c => ?_⟩
        have hin : M ⟨k * r.val + c.val, idx_in_grid r c⟩ = true := by
          simp only [M, decide_eq_true_eq]
          rw [Nat.mul_succ]; have := c.isLt; exact ⟨by omega, by omega⟩
        rw [hagree _ hin]
        exact hr_all c
      rw [hy0]
    have hle : certAt (rubinstein k) x ≤ weight M := certAt_le_of_isCert hcert
    have hw : weight M = k := weight_blockMask k k r
    omega
  · -- Case 2: every block `r` has a `false` bit; pick one `false` bit per block (`k` bits total)!
    have hall := (tribesNot_eq_one_iff k k x).mp h1
    let blockOf : Fin k → BoolVec k := fun r c => x ⟨k * r.val + c.val, idx_in_grid r c⟩
    let sel : Fin k → Fin k := fun r =>
      if h : firstFalseIdx (blockOf r) < k then ⟨firstFalseIdx (blockOf r), h⟩
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩
    have hsel_false : ∀ r : Fin k, blockOf r (sel r) = false := by
      intro r
      rcases firstFalseIdx_spec (blockOf r) (hall r) with ⟨hlt, hval⟩
      simp only [sel, hlt, ↓reduceDIte]
      exact hval
    let M : BoolVec (k * k) := fun i =>
      decide (i.val % k = (sel ⟨i.val / k, div_lt_of_lt_mul_c i.isLt⟩).val)
    have hcert : IsCert (rubinstein k) x M := by
      intro y hagree
      unfold rubinstein
      rw [h1]
      have hy1 : tribesNot k k y = 1 := by
        rw [tribesNot_eq_one_iff]
        intro r
        refine ⟨sel r, ?_⟩
        let idx : Fin (k * k) := ⟨k * r.val + (sel r).val, idx_in_grid r (sel r)⟩
        have hin : M idx = true := by
          simp only [M, idx, decide_eq_true_eq]
          have hmod : (k * r.val + (sel r).val) % k = (sel r).val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (sel r).isLt]
          have hdiv : (k * r.val + (sel r).val) / k = r.val := by
            rw [Nat.mul_add_div (Nat.lt_of_lt_of_le Nat.zero_lt_one hk), Nat.div_eq_of_lt (sel r).isLt, Nat.add_zero]
          have hfin : (⟨(k * r.val + (sel r).val) / k, div_lt_of_lt_mul_c (idx_in_grid r (sel r))⟩ : Fin k) = r := by
            apply Fin.ext; exact hdiv
          rw [hmod, hfin]
        rw [hagree idx hin]
        exact hsel_false r
      rw [hy1]
    have hle : certAt (rubinstein k) x ≤ weight M := certAt_le_of_isCert hcert
    have hw : weight M = k := weight_onePerBlock k hk k sel
    omega

/-- Exact Quartet Equalities for Rubinstein / Tribes-of-ANDs (ALL `k ≥ 1`):
    `s(f_k) = k`, `bs(f_k) = k`, `C(f_k) = k`, and `deg(f_k) = k²`. -/
theorem rubinstein_quartet_exact {k : Nat} (hk : 1 ≤ k) :
    maxSens (rubinstein k) = k ∧
    blockSens (rubinstein k) = k ∧
    certComplexity (rubinstein k) = k ∧
    fourierDeg (rubinstein k) = k * k := by
  have h1 : k ≤ maxSens (rubinstein k) := rubinstein_maxSens_ge_k hk
  have h2 : maxSens (rubinstein k) ≤ blockSens (rubinstein k) := maxSens_le_blockSens _
  have h3 : blockSens (rubinstein k) ≤ certComplexity (rubinstein k) := blockSens_le_certComplexity _
  have h4 : certComplexity (rubinstein k) ≤ k := rubinstein_certComplexity_le_k hk
  have hdeg : fourierDeg (rubinstein k) = k * k := rubinstein_fourierDeg_eq_sq hk
  exact ⟨by omega, by omega, by omega, hdeg⟩

/-- Exact `√n` Sharpness Witness of Huang's Sensitivity Theorem (ALL `k ≥ 1`, `n = k²`):
    `s(f_k)² = deg(f_k) = k²` and `s(f_k) = bs(f_k) = C(f_k) = k`. -/
theorem huang_sqrt_tightness {k : Nat} (hk : 1 ≤ k) :
    IsBooleanPM (rubinstein k) ∧
    maxSens (rubinstein k) * maxSens (rubinstein k) = fourierDeg (rubinstein k) ∧
    fourierDeg (rubinstein k) = k * k := by
  have ⟨hs, _, _, hdeg⟩ := rubinstein_quartet_exact hk
  exact ⟨rubinstein_isBoolean k, by rw [hs, hdeg], hdeg⟩

end BooleanComplexityQuartet
