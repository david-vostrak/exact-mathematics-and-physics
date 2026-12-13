-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet.FourierWalsh

namespace BooleanComplexityQuartet

/-! ## Local & Max Sensitivity, Influence-Degree Bounds, and Constant Rigidity -/

/-- Local sensitivity `s(f, x)`: number of coordinates `i` such that `f(x^{⊕ i}) ≠ f(x)`. -/
def sensAt {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : Nat :=
  countFin (fun i => decide (f x ≠ f (flipBit i x)))

/-- Maximum sensitivity `s(f) = max_x s(f, x)`. -/
def maxSens {n : Nat} (f : BoolVec n → Int) : Nat :=
  maxCube (fun x => sensAt f x)

theorem sensAt_le_n {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : sensAt f x ≤ n :=
  countFin_le_n _

theorem maxSens_le_n {n : Nat} (f : BoolVec n → Int) : maxSens f ≤ n :=
  maxCube_le (fun x => sensAt_le_n f x)

theorem sensAt_le_maxSens {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    sensAt f x ≤ maxSens f :=
  le_maxCube (fun y => sensAt f y) x

/-- Exact Identity: Average Sensitivity = Total Influence for ALL Boolean `f : {0,1}^n → {±1}`:
    `2^n ∑_x s(f, x) = ∑_S |S| · f̂(S)^2`. -/
theorem avg_sensitivity_eq_total_influence {n : Nat} {f : BoolVec n → Int}
    (hf : IsBooleanPM f) :
    (2 ^ n : Nat) * sumCube (fun x => (sensAt f x : Int)) = totalInfScaled f := by
  have h4 : 4 * ((2 ^ n : Nat) * sumCube (fun x => (sensAt f x : Int))) = 4 * totalInfScaled f := by
    rw [← total_dirichlet_eq_walsh f]
    have hdir : sumFin (fun i => coordDirichlet f i) = 4 * sumCube (fun x => (sensAt f x : Int)) := by
      unfold coordDirichlet
      rw [sumFin_swap_sumCube, ← sumCube_mul_left]
      apply sumCube_congr
      intro x
      unfold sensAt
      rw [countFin_eq_sumFin, ← sumFin_mul_left]
      apply sumFin_congr
      intro i
      rcases hf x with hx | hx <;> rcases hf (flipBit i x) with hy | hy <;>
        simp [hx, hy]
    rw [hdir]
    ac_rfl
  omega

/-- Exact Degree-Influence Inequality (Sharp Variance Form, ALL `n : Nat`, ALL `f : BoolVec n → Int`):
    `I[f] ≤ d · Var(f)` whenever `deg(f) ≤ d`. -/
theorem total_influence_le_deg_var {n : Nat} {f : BoolVec n → Int} {d : Nat}
    (hdeg : HasDegLe f d) :
    totalInfScaled f ≤ (d : Int) * varScaled f := by
  rw [varScaled_eq_sumCube_ne_zero]
  unfold totalInfScaled
  rw [← sumCube_mul_left]
  apply sumCube_le_sumCube
  intro S
  by_cases h0 : S = zeroVec
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases hle : weight S ≤ d
    · exact Int.mul_le_mul_of_nonneg_right (by omega) (int_sq_nonneg _)
    · have hw0 : walsh f S = 0 := hdeg S (by omega)
      simp [hw0]

/-- Exact Degree-Influence Inequality for Boolean `{±1}` functions:
    `4^n · I[f] ≤ deg(f) · 4^n`. -/
theorem total_influence_le_deg {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    totalInfScaled f ≤ (fourierDeg f : Int) * (4 ^ n : Nat) := by
  have h1 := total_influence_le_deg_var (hasDegLe_fourierDeg f)
  have hvar : varScaled f ≤ (4 ^ n : Nat) := by
    rw [varScaled_eq_sumCube_ne_zero, ← parseval_boolean hf]
    apply sumCube_le_sumCube
    intro S
    split
    · exact int_sq_nonneg _
    · exact Int.le_refl _
  have hmul : (fourierDeg f : Int) * varScaled f ≤ (fourierDeg f : Int) * (4 ^ n : Nat) :=
    Int.mul_le_mul_of_nonneg_left hvar (Int.natCast_nonneg _)
  exact Int.le_trans h1 hmul

/-- Average Sensitivity ≤ Fourier Degree for ALL Boolean `{±1}` functions (ALL `n : Nat`):
    `∑_x s(f, x) ≤ deg(f) · 2^n`. -/
theorem avg_sensitivity_le_deg {n : Nat} {f : BoolVec n → Int} (hf : IsBooleanPM f) :
    sumCube (fun x => (sensAt f x : Int)) ≤ (fourierDeg f : Int) * (2 ^ n : Nat) := by
  have h1 := total_influence_le_deg hf
  rw [← avg_sensitivity_eq_total_influence hf] at h1
  have hpow : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    have : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
    exact_mod_cast this
  rw [hpow] at h1
  have hpos : (0 : Int) < (2 ^ n : Nat) := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
    omega
  have h2 : ((2 ^ n : Nat) : Int) * sumCube (fun x => (sensAt f x : Int)) ≤
      ((2 ^ n : Nat) : Int) * ((fourierDeg f : Int) * ((2 ^ n : Nat) : Int)) := by
    calc ((2 ^ n : Nat) : Int) * sumCube (fun x => (sensAt f x : Int))
        ≤ (fourierDeg f : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) := h1
      _ = ((2 ^ n : Nat) : Int) * ((fourierDeg f : Int) * ((2 ^ n : Nat) : Int)) := by ac_rfl
  by_cases hle : sumCube (fun x => (sensAt f x : Int)) ≤ (fourierDeg f : Int) * (2 ^ n : Nat)
  · exact hle
  · exfalso
    have hgt : (fourierDeg f : Int) * (2 ^ n : Nat) < sumCube (fun x => (sensAt f x : Int)) := by omega
    have hdiff : 0 < sumCube (fun x => (sensAt f x : Int)) - (fourierDeg f : Int) * (2 ^ n : Nat) := by omega
    have hp := Int.mul_pos hpos hdiff
    rw [Int.mul_sub] at hp
    omega

/-- Combined Poincaré-Degree Chain: `Var(f) ≤ I[f] ≤ deg(f) · Var(f)`. -/
theorem poincare_degree_chain {n : Nat} (f : BoolVec n → Int) :
    varScaled f ≤ totalInfScaled f ∧ totalInfScaled f ≤ (fourierDeg f : Int) * varScaled f :=
  ⟨poincare_inequality f, total_influence_le_deg_var (hasDegLe_fourierDeg f)⟩

/-- Average sensitivity ≤ max sensitivity. -/
theorem avg_sensitivity_le_maxSens {n : Nat} (f : BoolVec n → Int) :
    sumCube (fun x => (sensAt f x : Int)) ≤ (maxSens f : Int) * (2 ^ n : Nat) := by
  have h1 : sumCube (fun x => (sensAt f x : Int)) ≤
      sumCube (fun (_ : BoolVec n) => (maxSens f : Int)) := by
    apply sumCube_le_sumCube
    intro x
    exact Int.ofNat_le.mpr (sensAt_le_maxSens f x)
  rw [sumCube_const, Int.mul_comm] at h1
  exact h1

/-- Helper: if `f` is invariant under every single-bit flip, then `f` is constant. -/
theorem const_of_flipBit_invariant : {n : Nat} → {f : BoolVec n → Int} →
    (∀ x (i : Fin n), f (flipBit i x) = f x) → ∀ x y, f x = f y
  | 0, _, _, x, y => by rw [boolVec_zero_eq x y]
  | _ + 1, f, hinv, x, y => by
    rw [← consBit_head_tail x, ← consBit_head_tail y]
    have htl : ∀ b (u v : BoolVec _), f (consBit b u) = f (consBit b v) := by
      intro b u v
      apply const_of_flipBit_invariant (f := fun z => f (consBit b z))
      intro z i
      have h := hinv (consBit b z) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      rw [flipBit_succ_consBit] at h
      exact h
    have hhd : ∀ (u : BoolVec _), f (consBit false u) = f (consBit true u) := by
      intro u
      have h := hinv (consBit true u) ⟨0, Nat.zero_lt_succ _⟩
      rw [flipBit_zero_consBit] at h
      exact h
    cases headBit x <;> cases headBit y
    · exact htl false (tailBits x) (tailBits y)
    · exact Eq.trans (htl false (tailBits x) (tailBits y)) (hhd (tailBits y))
    · exact Eq.trans (htl true (tailBits x) (tailBits y)) (hhd (tailBits y)).symm
    · exact htl true (tailBits x) (tailBits y)

/-- Sensitivity-Zero / Constant Rigidity: `s(f) = 0 ↔ f` is constant (ALL `n : Nat`). -/
theorem maxSens_eq_zero_iff_const {n : Nat} (f : BoolVec n → Int) :
    maxSens f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0
    apply const_of_flipBit_invariant
    intro x i
    have hx : sensAt f x = 0 := by
      have hle := sensAt_le_maxSens f x
      omega
    have hi := (countFin_eq_zero_iff _).mp hx i
    by_cases heq : f x = f (flipBit i x)
    · exact heq.symm
    · simp [heq] at hi
  · intro hconst
    have hle : maxSens f ≤ 0 := by
      apply maxCube_le
      intro x
      have hx : sensAt f x = 0 :=
        (countFin_eq_zero_iff _).mpr (fun i => by simp [hconst x (flipBit i x)])
      omega
    omega

/-- Total-Influence-Zero / Constant Rigidity: `I[f] = 0 ↔ f` is constant (ALL `n : Nat`). -/
theorem totalInf_eq_zero_iff_const {n : Nat} (f : BoolVec n → Int) :
    totalInfScaled f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0
    have hdir : (2 ^ n : Nat) * sumFin (fun i => coordDirichlet f i) = 0 := by
      rw [total_dirichlet_eq_walsh, h0]; rfl
    have hpos : (0 : Int) < (2 ^ n : Nat) := by
      have : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
      omega
    have hsum0 : sumFin (fun i => coordDirichlet f i) = 0 := by
      rcases Int.mul_eq_zero.mp hdir with h2 | hs
      · omega
      · exact hs
    apply const_of_flipBit_invariant
    intro x i
    have hcoord_nn : ∀ j, 0 ≤ coordDirichlet f j :=
      fun j => sumCube_nonneg (fun y => int_sq_nonneg _)
    have hci : coordDirichlet f i = 0 := by
      have hle : ∀ {m : Nat} (g : Fin m → Int), (∀ j, 0 ≤ g j) → sumFin g = 0 → ∀ j, g j = 0 := by
        intro m
        induction m with
        | zero => intro _ _ _ j; exact Fin.elim0 j
        | succ m ih =>
          intro g hnn hs ⟨k, hk⟩
          simp only [sumFin] at hs
          have h0g := hnn ⟨0, Nat.zero_lt_succ m⟩
          have htg := sumFin_nonneg (fun j => hnn ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          cases k with
          | zero => omega
          | succ r =>
            exact ih (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (fun j => hnn ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (by omega) ⟨r, Nat.lt_of_succ_lt_succ hk⟩
      exact hle (fun j => coordDirichlet f j) hcoord_nn hsum0 i
    have hpt := sumCube_eq_zero_of_nonneg (fun y => int_sq_nonneg _) hci x
    have hdiff := (int_sq_eq_zero_iff _).mp hpt
    omega
  · intro hconst
    have hdir : sumFin (fun i => coordDirichlet f i) = 0 := by
      calc sumFin (fun i => coordDirichlet f i)
          = sumFin (fun (_ : Fin n) => (0 : Int)) := by
            apply sumFin_congr
            intro i
            unfold coordDirichlet
            calc _ = sumCube (fun (_ : BoolVec n) => (0 : Int)) := by
                  apply sumCube_congr; intro x; rw [hconst x (flipBit i x)]; simp
              _ = 0 := sumCube_zero
        _ = 0 := sumFin_zero
    have h4 := total_dirichlet_eq_walsh f
    rw [hdir, Int.mul_zero] at h4
    omega

/-- Degree-Zero / Constant Rigidity: `deg(f) = 0 ↔ f` is constant (ALL `n : Nat`). -/
theorem fourierDeg_eq_zero_iff_const {n : Nat} (f : BoolVec n → Int) :
    fourierDeg f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0
    have hinf_le := total_influence_le_deg_var (hasDegLe_fourierDeg f)
    rw [h0] at hinf_le
    simp only [Int.ofNat_zero, Int.zero_mul] at hinf_le
    have hinf_nn : 0 ≤ totalInfScaled f :=
      sumCube_nonneg (fun S => Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _))
    have hinf0 : totalInfScaled f = 0 := by omega
    exact (totalInf_eq_zero_iff_const f).mp hinf0
  · intro hconst
    have hdeg0 : HasDegLe f 0 := by
      intro S hgt
      have hne : S ≠ zeroVec := by intro hz; rw [hz, weight_zeroVec] at hgt; omega
      have hval : ∀ x, f x = f zeroVec := fun x => hconst x zeroVec
      rw [walsh_congr hval S, walsh_const]
      simp [hne]
    have hle := fourierDeg_le_of_hasDegLe hdeg0
    omega

/-! ## Universal `Fin` Quantifiers, Block Sensitivity, Certificates, and Decision Trees -/

/-- Universal Boolean quantifier over `Fin n`. -/
def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p ⟨0, Nat.zero_lt_succ _⟩ && allFin (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem allFin_eq_true_iff : {n : Nat} → (p : Fin n → Bool) →
    (allFin p = true ↔ ∀ i, p i = true)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, p => by
    simp only [allFin, Bool.and_eq_true]
    rw [allFin_eq_true_iff]
    constructor
    · rintro ⟨h0, ht⟩ ⟨i, hi⟩
      cases i with
      | zero => exact h0
      | succ j => exact ht ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ _⟩, fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩

/-- Existential Boolean quantifier over `Fin n`. -/
def anyFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, p => p ⟨0, Nat.zero_lt_succ _⟩ || anyFin (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem anyFin_eq_true_iff : {n : Nat} → (p : Fin n → Bool) →
    (anyFin p = true ↔ ∃ i, p i = true)
  | 0, _ => ⟨fun h => by simp [anyFin] at h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | _ + 1, p => by
    simp only [anyFin, Bool.or_eq_true]
    rw [anyFin_eq_true_iff]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, h0⟩
      · exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      cases i with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, h⟩

/-- Prepend a color in `Fin m` to a coloring `Fin n → Fin m`. -/
def consFin {n m : Nat} (c : Fin m) (g : Fin n → Fin m) : Fin (n + 1) → Fin m
  | ⟨0, _⟩ => c
  | ⟨j + 1, h⟩ => g ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Existential quantifier over colorings `Fin n → Fin m`. -/
def existsColoring : {n : Nat} → (m : Nat) → ((Fin n → Fin m) → Bool) → Bool
  | 0, _, p => p (fun i => Fin.elim0 i)
  | _ + 1, m, p => anyFin (fun c : Fin m => existsColoring m (fun g => p (consFin c g)))

theorem existsColoring_eq_true_iff : {n : Nat} → (m : Nat) → (p : (Fin n → Fin m) → Bool) →
    (existsColoring m p = true ↔ ∃ g, p g = true)
  | 0, _, p => by
    constructor
    · intro h; exact ⟨fun i => Fin.elim0 i, h⟩
    · rintro ⟨g, hg⟩
      have heq : g = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
      simpa [existsColoring, ← heq] using hg
  | _ + 1, m, p => by
    simp only [existsColoring]
    rw [anyFin_eq_true_iff]
    constructor
    · rintro ⟨c, hc⟩
      rcases (existsColoring_eq_true_iff m _).mp hc with ⟨g, hg⟩
      exact ⟨consFin c g, hg⟩
    · rintro ⟨g, hg⟩
      refine ⟨g ⟨0, Nat.zero_lt_succ _⟩, (existsColoring_eq_true_iff m _).mpr ?_⟩
      refine ⟨fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
      have heq : consFin (g ⟨0, Nat.zero_lt_succ _⟩) (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = g := by
        funext ⟨i, hi⟩; cases i <;> rfl
      rwa [heq]

/-- Pairwise disjointness of two Boolean blocks. -/
def BlocksDisjoint {n : Nat} (B1 B2 : BoolVec n) : Prop :=
  ∀ i, ¬(B1 i = true ∧ B2 i = true)

/-- Valid sensitive block family at `x`: every block is sensitive and blocks are pairwise disjoint. -/
def IsSensBlockFamily {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : List (BoolVec n) → Prop
  | [] => True
  | B :: Bs =>
      f (flipBlock B x) ≠ f x ∧ (∀ B' ∈ Bs, BlocksDisjoint B B') ∧ IsSensBlockFamily f x Bs

/-- Block extracted from color `j + 1` of a `(k + 1)`-coloring. -/
def colorBlock {n k : Nat} (c : Fin n → Fin (k + 1)) (j : Fin k) : BoolVec n :=
  fun i => decide ((c i).val = j.val + 1)

/-- Convert a `(k + 1)`-coloring to a list of `k` disjoint blocks. -/
def blocksOfColoring {n : Nat} : (k : Nat) → (Fin n → Fin (k + 1)) → List (BoolVec n)
  | 0, _ => []
  | k + 1, c =>
      colorBlock c ⟨k, Nat.lt_succ_self k⟩ ::
        blocksOfColoring k (fun i =>
          if h : (c i).val < k + 1 then ⟨(c i).val, h⟩ else ⟨0, Nat.zero_lt_succ k⟩)

theorem blocksOfColoring_length {n : Nat} : (k : Nat) → (c : Fin n → Fin (k + 1)) →
    (blocksOfColoring k c).length = k
  | 0, _ => rfl
  | k + 1, c => by
    simp only [blocksOfColoring, List.length_cons]
    rw [blocksOfColoring_length k]

theorem blocksOfColoring_mem_eq {n : Nat} : (k : Nat) → (c : Fin n → Fin (k + 1)) →
    ∀ B ∈ blocksOfColoring k c, ∃ j : Fin k, B = colorBlock c j
  | 0, _, _, h => by simp [blocksOfColoring] at h
  | k + 1, c, B, h => by
    simp only [blocksOfColoring, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
    · rcases blocksOfColoring_mem_eq k _ B hmem with ⟨j, rfl⟩
      refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      funext i
      simp only [colorBlock]
      by_cases hlt : (c i).val < k + 1
      · simp only [hlt, ↓reduceDIte]
      · have hne2 : ¬((c i).val = j.val + 1) := by omega
        simp only [hlt, ↓reduceDIte, hne2, decide_false, Nat.zero_ne_add_one]

theorem blocksOfColoring_isSens {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    (k : Nat) → (c : Fin n → Fin (k + 1)) →
    (∀ j : Fin k, f (flipBlock (colorBlock c j) x) ≠ f x) →
    IsSensBlockFamily f x (blocksOfColoring k c)
  | 0, _, _ => trivial
  | k + 1, c, hsens => by
    simp only [blocksOfColoring, IsSensBlockFamily]
    let c' : Fin n → Fin (k + 1) := fun i =>
      if h : (c i).val < k + 1 then ⟨(c i).val, h⟩ else ⟨0, Nat.zero_lt_succ k⟩
    refine ⟨hsens ⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
    · intro B' hmem i ⟨h1, h2⟩
      rcases blocksOfColoring_mem_eq k c' B' hmem with ⟨j, rfl⟩
      simp only [colorBlock, decide_eq_true_eq] at h1 h2
      have hlt : ¬((c i).val < k + 1) := by omega
      simp only [c', hlt, ↓reduceDIte] at h2
      omega
    · apply blocksOfColoring_isSens f x k c'
      intro j
      have heq : colorBlock c' j = colorBlock c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
        funext i
        simp only [colorBlock, c']
        by_cases hlt : (c i).val < k + 1
        · simp only [hlt, ↓reduceDIte]
        · have hne2 : ¬((c i).val = j.val + 1) := by omega
          simp only [hlt, ↓reduceDIte, hne2, decide_false, Nat.zero_ne_add_one]
      rw [heq]
      exact hsens ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

/-- Convert a valid disjoint block family of length `k` into a `(k + 1)`-coloring. -/
def coloringOfBlocks {n : Nat} : (Bs : List (BoolVec n)) → Fin n → Fin (Bs.length + 1)
  | [], _ => ⟨0, Nat.zero_lt_succ 0⟩
  | B :: Bs, i =>
      if B i then ⟨Bs.length + 1, Nat.lt_succ_self _⟩
      else ⟨(coloringOfBlocks Bs i).val, Nat.lt_succ_of_lt (coloringOfBlocks Bs i).isLt⟩

theorem colorBlock_coloringOfBlocks_last {n : Nat} (B : BoolVec n) (Bs : List (BoolVec n)) :
    colorBlock (coloringOfBlocks (B :: Bs)) ⟨Bs.length, Nat.lt_succ_self Bs.length⟩ = B := by
  funext i
  simp only [colorBlock, coloringOfBlocks]
  by_cases hBi : B i = true
  · simp [hBi]
  · have hBf : B i = false := by cases h0 : B i <;> simp_all
    have hlt := (coloringOfBlocks Bs i).isLt
    simp only [hBf, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    omega

theorem colorBlock_coloringOfBlocks_lt {n : Nat} (B : BoolVec n) (Bs : List (BoolVec n))
    (hdisj : ∀ B' ∈ Bs, BlocksDisjoint B B')
    (hsens : ∀ j : Fin Bs.length, colorBlock (coloringOfBlocks Bs) j ∈ Bs)
    (j : Fin Bs.length) :
    colorBlock (coloringOfBlocks (B :: Bs)) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
      colorBlock (coloringOfBlocks Bs) j := by
  funext i
  simp only [colorBlock, coloringOfBlocks]
  by_cases hBi : B i = true
  · have hne1 : ¬(Bs.length + 1 = j.val + 1) := by omega
    have hmem := hsens j
    have hd := hdisj _ hmem i
    have hne2 : colorBlock (coloringOfBlocks Bs) j i = false := by
      cases hval : colorBlock (coloringOfBlocks Bs) j i
      · rfl
      · exfalso; exact hd ⟨hBi, hval⟩
    simp only [colorBlock, decide_eq_false_iff_not] at hne2
    simp only [hBi, ↓reduceIte, hne2, decide_false, decide_eq_false_iff_not]
    omega
  · have hBf : B i = false := by cases h0 : B i <;> simp_all
    simp [hBf]

/-- Pairwise disjointness of a list of Boolean blocks. -/
def PairwiseDisjoint {n : Nat} : List (BoolVec n) → Prop
  | [] => True
  | B :: Bs => (∀ B' ∈ Bs, BlocksDisjoint B B') ∧ PairwiseDisjoint Bs

theorem IsSensBlockFamily.pairwiseDisjoint {n : Nat} {f : BoolVec n → Int} {x : BoolVec n} :
    {Bs : List (BoolVec n)} → IsSensBlockFamily f x Bs → PairwiseDisjoint Bs
  | [], _ => trivial
  | _ :: _, ⟨_, hd, htl⟩ => ⟨hd, htl.pairwiseDisjoint⟩

theorem coloringOfBlocks_mem_and_sens {n : Nat} {f : BoolVec n → Int} {x : BoolVec n} :
    (Bs : List (BoolVec n)) → IsSensBlockFamily f x Bs →
    (∀ j : Fin Bs.length, colorBlock (coloringOfBlocks Bs) j ∈ Bs) ∧
    (∀ j : Fin Bs.length, f (flipBlock (colorBlock (coloringOfBlocks Bs) j) x) ≠ f x)
  | [], _ => ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | B :: Bs, ⟨hB, hdisj, htl⟩ => by
    have ⟨ih_mem, ih_sens⟩ := coloringOfBlocks_mem_and_sens Bs htl
    constructor
    · intro ⟨idx, hidx⟩
      by_cases heq : idx = Bs.length
      · subst heq
        rw [colorBlock_coloringOfBlocks_last]
        exact List.mem_cons_self
      · have hlt : idx < Bs.length := by simp at hidx; omega
        have heqB := colorBlock_coloringOfBlocks_lt B Bs hdisj ih_mem ⟨idx, hlt⟩
        have hfin : (⟨idx, hidx⟩ : Fin (B :: Bs).length) = ⟨(⟨idx, hlt⟩ : Fin Bs.length).val, Nat.lt_succ_of_lt hlt⟩ := rfl
        rw [hfin, heqB]
        exact List.mem_cons_of_mem B (ih_mem ⟨idx, hlt⟩)
    · intro ⟨idx, hidx⟩
      by_cases heq : idx = Bs.length
      · subst heq
        rw [colorBlock_coloringOfBlocks_last]
        exact hB
      · have hlt : idx < Bs.length := by simp at hidx; omega
        have heqB := colorBlock_coloringOfBlocks_lt B Bs hdisj ih_mem ⟨idx, hlt⟩
        have hfin : (⟨idx, hidx⟩ : Fin (B :: Bs).length) = ⟨(⟨idx, hlt⟩ : Fin Bs.length).val, Nat.lt_succ_of_lt hlt⟩ := rfl
        rw [hfin, heqB]
        exact ih_sens ⟨idx, hlt⟩

/-- Decidable check: does `f` have a sensitive block family of size `k` at `x`? -/
def hasBsAtGeBool {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) (k : Nat) : Bool :=
  existsColoring (k + 1) (fun c => allFin (fun j : Fin k => decide (f (flipBlock (colorBlock c j) x) ≠ f x)))

theorem hasBsAtGeBool_eq_true_iff {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) (k : Nat) :
    hasBsAtGeBool f x k = true ↔ ∃ Bs, IsSensBlockFamily f x Bs ∧ Bs.length = k := by
  unfold hasBsAtGeBool
  rw [existsColoring_eq_true_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [allFin_eq_true_iff] at hc
    refine ⟨blocksOfColoring k c, blocksOfColoring_isSens f x k c ?_, blocksOfColoring_length k c⟩
    intro j
    have hj := hc j
    simpa using hj
  · rintro ⟨Bs, hBs, rfl⟩
    refine ⟨coloringOfBlocks Bs, ?_⟩
    rw [allFin_eq_true_iff]
    intro j
    have hs := (coloringOfBlocks_mem_and_sens Bs hBs).2 j
    simpa using hs

/-- Certificate predicate: fixing coordinates in `M` to match `x` determines `f(y) = f(x)`. -/
def IsCert {n : Nat} (f : BoolVec n → Int) (x M : BoolVec n) : Prop :=
  ∀ y, (∀ i, M i = true → y i = x i) → f y = f x

/-- Decidable certificate check. -/
def isCertBool {n : Nat} (f : BoolVec n → Int) (x M : BoolVec n) : Bool :=
  allCube (fun y => !(allFin (fun i => !M i || (y i == x i))) || decide (f y = f x))

theorem isCertBool_eq_true_iff {n : Nat} (f : BoolVec n → Int) (x M : BoolVec n) :
    isCertBool f x M = true ↔ IsCert f x M := by
  unfold isCertBool IsCert
  rw [allCube_eq_true_iff]
  constructor
  · intro h y hagree
    have hy := h y
    have hall : allFin (fun i => !M i || (y i == x i)) = true := by
      rw [allFin_eq_true_iff]
      intro i
      cases hMi : M i
      · simp
      · simp [hagree i hMi]
    rw [hall] at hy
    simpa using hy
  · intro h y
    by_cases hall : allFin (fun i => !M i || (y i == x i)) = true
    · rw [hall]
      have hagree : ∀ i, M i = true → y i = x i := by
        intro i hMi
        have hi := (allFin_eq_true_iff _).mp hall i
        simp [hMi] at hi
        exact hi
      simp [h y hagree]
    · have hf : allFin (fun i => !M i || (y i == x i)) = false := by
        cases h0 : allFin (fun i => !M i || (y i == x i))
        · rfl
        · exact absurd h0 hall
      simp [hf]

/-- Helper: every sensitive block at `x` must intersect every certificate `M` at `x`. -/
theorem sensBlock_hits_cert {n : Nat} {f : BoolVec n → Int} {x B M : BoolVec n}
    (hB : f (flipBlock B x) ≠ f x) (hM : IsCert f x M) :
    ∃ i : Fin n, M i = true ∧ B i = true := by
  have hall_not : ¬(∀ i, M i = true → flipBlock B x i = x i) := by
    intro hagree
    exact hB (hM (flipBlock B x) hagree)
  -- Constructively extract an index using `anyFin`
  have hany : anyFin (fun i => M i && B i) = true := by
    cases h0 : anyFin (fun i => M i && B i)
    · exfalso
      apply hall_not
      intro i hMi
      have hbi : B i = false := by
        cases hB0 : B i
        · rfl
        · exfalso
          have ht : anyFin (fun j => M j && B j) = true :=
            (anyFin_eq_true_iff _).mpr ⟨i, by simp [hMi, hB0]⟩
          rw [h0] at ht
          cases ht
      simp [flipBlock, xorVec, hbi]
    · rfl
  rcases (anyFin_eq_true_iff _).mp hany with ⟨i, hi⟩
  simp only [Bool.and_eq_true] at hi
  exact ⟨i, hi⟩

/-- Helper: clearing one `true` coordinate from `M` decreases its weight by 1. -/
def clearBit {n : Nat} (i : Fin n) (M : BoolVec n) : BoolVec n :=
  fun j => if j = i then false else M j

theorem weight_clearBit {n : Nat} (i : Fin n) (M : BoolVec n) (hMi : M i = true) :
    weight (clearBit i M) + 1 = weight M := by
  have hclear : clearBit i M = xorVec M (singletonVec i) := by
    funext j
    simp only [clearBit, xorVec, singletonVec]
    by_cases h : j = i
    · subst h; simp [hMi]
    · simp [h]
  rw [hclear, weight_xor_singleton, hMi]
  simp only [↓reduceIte]
  have hpos : 0 < weight M := by
    apply weight_pos_of_ne_zero
    intro hz; have := congrFun hz i; simp [zeroVec, hMi] at this
  omega

/-- Fundamental Disjoint-Hitting Inequality: `Bs.length ≤ weight M` for any sensitive block family `Bs`
    and any certificate `M` at `x`. -/
theorem blockFamily_length_le_mask {n : Nat} :
    (Bs : List (BoolVec n)) → (M : BoolVec n) →
    (∀ B ∈ Bs, ∃ i, M i = true ∧ B i = true) →
    PairwiseDisjoint Bs →
    Bs.length ≤ weight M
  | [], _, _, _ => Nat.zero_le _
  | B :: Bs, M, hhit, ⟨hdisj, hpd⟩ => by
    rcases hhit B List.mem_cons_self with ⟨i, hMi, hBi⟩
    have hhit' : ∀ B' ∈ Bs, ∃ j, clearBit i M j = true ∧ B' j = true := by
      intro B' hmem
      rcases hhit B' (List.mem_cons_of_mem B hmem) with ⟨j, hMj, hB'j⟩
      refine ⟨j, ?_, hB'j⟩
      have hne : j ≠ i := by
        intro heq; subst heq
        exact hdisj B' hmem j ⟨hBi, hB'j⟩
      simp [clearBit, hne, hMj]
    have ih := blockFamily_length_le_mask Bs (clearBit i M) hhit' hpd
    have hw := weight_clearBit i M hMi
    simp only [List.length_cons]
    omega

theorem blockFamily_length_le_cert {n : Nat} {f : BoolVec n → Int} {x M : BoolVec n}
    {Bs : List (BoolVec n)} (hBs : IsSensBlockFamily f x Bs) (hM : IsCert f x M) :
    Bs.length ≤ weight M := by
  apply blockFamily_length_le_mask Bs M _ hBs.pairwiseDisjoint
  intro B hmem
  have hsens : ∀ {Ls : List (BoolVec n)}, IsSensBlockFamily f x Ls → ∀ B' ∈ Ls, f (flipBlock B' x) ≠ f x := by
    intro Ls
    induction Ls with
    | nil => intro _ _ h; cases h
    | cons A As ih =>
      intro ⟨hA, _, hAs⟩ B' hmem'
      simp only [List.mem_cons] at hmem'
      rcases hmem' with rfl | hrest
      · exact hA
      · exact ih hAs B' hrest
  exact sensBlock_hits_cert (hsens hBs B hmem) hM

theorem blockFamily_length_le_n {n : Nat} {f : BoolVec n → Int} {x : BoolVec n}
    {Bs : List (BoolVec n)} (hBs : IsSensBlockFamily f x Bs) :
    Bs.length ≤ n := by
  have hone : IsCert f x oneVec := by
    intro y hagree
    have heq : y = x := by funext i; exact hagree i rfl
    rw [heq]
  have hle := blockFamily_length_le_cert hBs hone
  rwa [weight_oneVec] at hle

/-- Exact computable local block sensitivity `bs(f, x)`. -/
def bsAt {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : Nat :=
  maxFin (fun k : Fin (n + 1) => if hasBsAtGeBool f x k.val then k.val else 0)

/-- Exact computable global block sensitivity `bs(f) = max_x bs(f, x)`. -/
def blockSens {n : Nat} (f : BoolVec n → Int) : Nat :=
  maxCube (fun x => bsAt f x)

theorem bsAt_ge_of_family {n : Nat} {f : BoolVec n → Int} {x : BoolVec n}
    {Bs : List (BoolVec n)} (hBs : IsSensBlockFamily f x Bs) :
    Bs.length ≤ bsAt f x := by
  have hlt : Bs.length < n + 1 := Nat.lt_succ_of_le (blockFamily_length_le_n hBs)
  have htrue : hasBsAtGeBool f x Bs.length = true :=
    (hasBsAtGeBool_eq_true_iff f x Bs.length).mpr ⟨Bs, hBs, rfl⟩
  have hle := le_maxFin (fun k : Fin (n + 1) => if hasBsAtGeBool f x k.val then k.val else 0)
    ⟨Bs.length, hlt⟩
  simpa [bsAt, htrue] using hle

theorem exists_family_eq_bsAt {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    ∃ Bs, IsSensBlockFamily f x Bs ∧ Bs.length = bsAt f x := by
  rcases exists_eq_maxFin (Nat.zero_lt_succ n)
    (fun k : Fin (n + 1) => if hasBsAtGeBool f x k.val then k.val else 0) with ⟨k, hk⟩
  by_cases ht : hasBsAtGeBool f x k.val = true
  · have hval : k.val = bsAt f x := by simpa [bsAt, ht] using hk
    rw [← hval]
    exact (hasBsAtGeBool_eq_true_iff f x k.val).mp ht
  · have hval : bsAt f x = 0 := by
      have hf : hasBsAtGeBool f x k.val = false := by
        cases h0 : hasBsAtGeBool f x k.val
        · rfl
        · exact absurd h0 ht
      simpa [bsAt, hf] using hk.symm
    exact ⟨[], trivial, by simp [hval]⟩

/-- Construct singleton block family from sensitive coordinates. -/
def sensSingletonBlocks {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    (k : Nat) → k ≤ n → List (BoolVec n)
  | 0, _ => []
  | k + 1, hk =>
      let idx : Fin n := ⟨k, hk⟩
      let rest := sensSingletonBlocks f x k (Nat.le_of_lt hk)
      if f x ≠ f (flipBit idx x) then singletonVec idx :: rest else rest

theorem countFin_split_last : (m : Nat) → (q : Fin (m + 1) → Bool) →
    countFin q = (if q ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) +
      countFin (fun i : Fin m => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  | 0, q => by simp [countFin]
  | m + 1, q => by
    have ih := countFin_split_last m (fun i => q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    change (if q ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
        countFin (fun i : Fin (m + 1) => q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
      (if q ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then 1 else 0) +
        ((if q ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
         countFin (fun i : Fin m => q ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
    rw [ih]
    exact Nat.add_left_comm _ _ _

theorem sensSingletonBlocks_spec {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    (k : Nat) → (hk : k ≤ n) →
    IsSensBlockFamily f x (sensSingletonBlocks f x k hk) ∧
    (∀ B ∈ sensSingletonBlocks f x k hk, ∀ j : Fin n, B j = true → j.val < k) ∧
    (sensSingletonBlocks f x k hk).length =
      countFin (fun i : Fin k => decide (f x ≠ f (flipBit ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ x)))
  | 0, _ => ⟨trivial, fun _ h => by simp [sensSingletonBlocks] at h, rfl⟩
  | k + 1, hk => by
    have ⟨ih_fam, ih_lt, ih_len⟩ := sensSingletonBlocks_spec f x k (Nat.le_of_lt hk)
    by_cases hs : f x ≠ f (flipBit ⟨k, hk⟩ x)
    · have hdef : sensSingletonBlocks f x (k + 1) hk =
          singletonVec ⟨k, hk⟩ :: sensSingletonBlocks f x k (Nat.le_of_lt hk) := by
        simp [sensSingletonBlocks, hs]
      rw [hdef]
      refine ⟨⟨?_, ?_, ih_fam⟩, ?_, ?_⟩
      · rw [flipBlock, ← flipBit_eq_xor_singleton]
        exact hs.symm
      · intro B' hmem j ⟨h1, h2⟩
        have hlt := ih_lt B' hmem j h2
        simp only [singletonVec, decide_eq_true_eq] at h1
        have hv : j.val = k := congrArg Fin.val h1
        omega
      · intro B hmem j hBj
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · simp only [singletonVec, decide_eq_true_eq] at hBj
          have hv : j.val = k := congrArg Fin.val hBj
          omega
        · exact Nat.lt_succ_of_lt (ih_lt B hrest j hBj)
      · simp only [List.length_cons, ih_len]
        rw [countFin_split_last k]
        simp [hs]
        omega
    · have hdef : sensSingletonBlocks f x (k + 1) hk =
          sensSingletonBlocks f x k (Nat.le_of_lt hk) := by
        simp [sensSingletonBlocks, hs]
      rw [hdef]
      refine ⟨ih_fam, fun B hmem j hBj => Nat.lt_succ_of_lt (ih_lt B hmem j hBj), ?_⟩
      rw [ih_len, countFin_split_last k]
      simp [hs]

/-- Exact Universal Inequality `s(f) ≤ bs(f)` (ALL `n : Nat`, ALL `f`). -/
theorem maxSens_le_blockSens {n : Nat} (f : BoolVec n → Int) :
    maxSens f ≤ blockSens f := by
  apply maxCube_mono
  intro x
  have ⟨hfam, _, hlen⟩ := sensSingletonBlocks_spec f x n (Nat.le_refl n)
  have hge := bsAt_ge_of_family hfam
  have hsame : sensAt f x = (sensSingletonBlocks f x n (Nat.le_refl n)).length := by
    rw [hlen]; rfl
  omega

/-- Exact computable local certificate complexity `C(f, x)`. -/
def certAt {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) : Nat :=
  minCube (fun M => if isCertBool f x M then weight M else n)

/-- Exact computable certificate complexity `C(f) = max_x C(f, x)`. -/
def certComplexity {n : Nat} (f : BoolVec n → Int) : Nat :=
  maxCube (fun x => certAt f x)

theorem certAt_le_of_isCert {n : Nat} {f : BoolVec n → Int} {x M : BoolVec n}
    (hM : IsCert f x M) : certAt f x ≤ weight M := by
  have ht : isCertBool f x M = true := (isCertBool_eq_true_iff f x M).mpr hM
  have hle := minCube_le (fun N => if isCertBool f x N then weight N else n) M
  simpa [certAt, ht] using hle

theorem exists_cert_eq_certAt {n : Nat} (f : BoolVec n → Int) (x : BoolVec n) :
    ∃ M, IsCert f x M ∧ weight M = certAt f x := by
  rcases exists_eq_minCube (fun M => if isCertBool f x M then weight M else n) with ⟨M, hM⟩
  by_cases ht : isCertBool f x M = true
  · refine ⟨M, (isCertBool_eq_true_iff f x M).mp ht, ?_⟩
    simpa [certAt, ht] using hM
  · have hval : certAt f x = n := by
      have hf : isCertBool f x M = false := by
        cases h0 : isCertBool f x M
        · rfl
        · exact absurd h0 ht
      simpa [certAt, hf] using hM.symm
    refine ⟨oneVec, ?_, by rw [weight_oneVec, hval]⟩
    intro y hagree
    have heq : y = x := by funext i; exact hagree i rfl
    rw [heq]

/-- Exact Universal Inequality `bs(f) ≤ C(f)` (ALL `n : Nat`, ALL `f`). -/
theorem blockSens_le_certComplexity {n : Nat} (f : BoolVec n → Int) :
    blockSens f ≤ certComplexity f := by
  apply maxCube_mono
  intro x
  rcases exists_family_eq_bsAt f x with ⟨Bs, hBs, hlen⟩
  rcases exists_cert_eq_certAt f x with ⟨M, hM, hw⟩
  have hle := blockFamily_length_le_cert hBs hM
  omega

/-- Deterministic Boolean decision tree over `n` variables. -/
inductive DecisionTree (n : Nat) where
  | leaf (val : Int) : DecisionTree n
  | branch (var : Fin n) (lo hi : DecisionTree n) : DecisionTree n

/-- Evaluate a decision tree on input `x`. -/
def evalDT {n : Nat} : DecisionTree n → BoolVec n → Int
  | .leaf v, _ => v
  | .branch i lo hi, x => if x i then evalDT hi x else evalDT lo x

/-- Depth (worst-case query complexity) of a decision tree. -/
def dtDepth {n : Nat} : DecisionTree n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max (dtDepth lo) (dtDepth hi)

/-- Predicate: decision tree `T` computes `f`. -/
def ComputesDT {n : Nat} (T : DecisionTree n) (f : BoolVec n → Int) : Prop :=
  ∀ x, evalDT T x = f x

/-- Mask of variables queried along the path of `T` on input `x`. -/
def queriedMask {n : Nat} : DecisionTree n → BoolVec n → BoolVec n
  | .leaf _, _ => zeroVec
  | .branch i lo hi, x =>
      let sub := if x i then queriedMask hi x else queriedMask lo x
      fun j => if j = i then true else sub j

theorem weight_setBit_le {n : Nat} (i : Fin n) (M : BoolVec n) :
    weight (fun j => if j = i then true else M j) ≤ weight M + 1 := by
  by_cases hMi : M i = true
  · have heq : (fun j => if j = i then true else M j) = M := by
      funext j; by_cases h : j = i
      · subst h; simp [hMi]
      · simp [h]
    rw [heq]; omega
  · have hMf : M i = false := by
      cases h0 : M i
      · rfl
      · exact absurd h0 hMi
    have heq : (fun j => if j = i then true else M j) = xorVec M (singletonVec i) := by
      funext j
      simp only [xorVec, singletonVec]
      by_cases h : j = i
      · subst h; simp [hMf]
      · simp [h]
    rw [heq, weight_xor_singleton, hMf]
    simp

theorem queriedMask_weight_le_depth {n : Nat} :
    (T : DecisionTree n) → (x : BoolVec n) → weight (queriedMask T x) ≤ dtDepth T
  | .leaf _, _ => by simp [queriedMask, dtDepth]
  | .branch i lo hi, x => by
    simp only [queriedMask, dtDepth]
    have h1 := weight_setBit_le i (if x i then queriedMask hi x else queriedMask lo x)
    cases hxi : x i
    · simp only [hxi, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      have ih := queriedMask_weight_le_depth lo x
      omega
    · simp only [hxi, ↓reduceIte] at h1 ⊢
      have ih := queriedMask_weight_le_depth hi x
      omega

theorem queriedMask_isCert {n : Nat} :
    (T : DecisionTree n) → (x : BoolVec n) → IsCert (evalDT T) x (queriedMask T x)
  | .leaf _, _, _, _ => rfl
  | .branch i lo hi, x, y, hagree => by
    simp only [evalDT]
    have hyi : y i = x i := by
      apply hagree i
      simp [queriedMask]
    rw [hyi]
    cases hxi : x i
    · apply queriedMask_isCert lo x y
      intro j hMj
      apply hagree j
      simp only [queriedMask, hxi, Bool.false_eq_true, ↓reduceIte]
      by_cases h : j = i <;> simp [h, hMj]
    · apply queriedMask_isCert hi x y
      intro j hMj
      apply hagree j
      simp only [queriedMask, hxi, ↓reduceIte]
      by_cases h : j = i <;> simp [h, hMj]

/-- Exact Universal Inequality `C(f) ≤ D(f)` (ALL `n : Nat`, ALL decision trees `T`). -/
theorem certComplexity_le_dtDepth {n : Nat} {T : DecisionTree n} {f : BoolVec n → Int}
    (hT : ComputesDT T f) : certComplexity f ≤ dtDepth T := by
  apply maxCube_le
  intro x
  have hcert : IsCert f x (queriedMask T x) := by
    intro y hagree
    rw [← hT y, ← hT x]
    exact queriedMask_isCert T x y hagree
  exact Nat.le_trans (certAt_le_of_isCert hcert) (queriedMask_weight_le_depth T x)

/-- Exact Universal Inequality `deg(f) ≤ D(f)` (ALL `n : Nat`, ALL decision trees `T`). -/
theorem hasDegLe_evalDT {n : Nat} : (T : DecisionTree n) → HasDegLe (evalDT T) (dtDepth T)
  | .leaf v => by
    intro S hgt
    have hne : S ≠ zeroVec := by intro hz; rw [hz, weight_zeroVec] at hgt; simp [dtDepth] at hgt
    rw [walsh_congr (fun _ => rfl) S]
    change walsh (fun _ => v) S = 0
    rw [walsh_const]; simp [hne]
  | .branch i lo hi => by
    intro S hgt
    simp only [dtDepth] at hgt
    have h2 : ∀ x, 2 * evalDT (.branch i lo hi) x =
        (evalDT lo x + evalDT hi x) + (evalDT lo x - evalDT hi x) * chi (singletonVec i) x := by
      intro x
      simp only [evalDT, chi_singleton]
      cases x i <;> simp <;> omega
    have hw := walsh_congr h2 S
    rw [walsh_mul_left, walsh_add, walsh_add, walsh_mul_chi, walsh_sub] at hw
    have hlo1 : walsh (evalDT lo) S = 0 := hasDegLe_evalDT lo S (by omega)
    have hhi1 : walsh (evalDT hi) S = 0 := hasDegLe_evalDT hi S (by omega)
    have hw_xor : weight S ≤ weight (xorVec S (singletonVec i)) + 1 := weight_xor_singleton_ge S i
    have hlo2 : walsh (evalDT lo) (xorVec S (singletonVec i)) = 0 :=
      hasDegLe_evalDT lo _ (by omega)
    have hhi2 : walsh (evalDT hi) (xorVec S (singletonVec i)) = 0 :=
      hasDegLe_evalDT hi _ (by omega)
    rw [hlo1, hhi1, hlo2, hhi2] at hw
    omega

theorem fourierDeg_le_dtDepth {n : Nat} {T : DecisionTree n} {f : BoolVec n → Int}
    (hT : ComputesDT T f) : fourierDeg f ≤ dtDepth T := by
  apply fourierDeg_le_of_hasDegLe
  intro S hgt
  rw [← walsh_congr hT S]
  exact hasDegLe_evalDT T S hgt

/-- Unified Boolean Complexity Quartet Chain (ALL `n : Nat`, ALL `f`, ALL decision trees `T`):
    `s(f) ≤ bs(f) ≤ C(f) ≤ D(f)` and `deg(f) ≤ D(f)`. -/
theorem boolean_complexity_quartet_chain {n : Nat} {T : DecisionTree n} {f : BoolVec n → Int}
    (hT : ComputesDT T f) :
    maxSens f ≤ blockSens f ∧
    blockSens f ≤ certComplexity f ∧
    certComplexity f ≤ dtDepth T ∧
    fourierDeg f ≤ dtDepth T :=
  ⟨maxSens_le_blockSens f,
   blockSens_le_certComplexity f,
   certComplexity_le_dtDepth hT,
   fourierDeg_le_dtDepth hT⟩

/-! ## Schwartz-Zippel / Nisan-Szegedy Support Lower Bound on `{0, 1}^n` -/

/-- Exact count of inputs `x ∈ {0, 1}^n` satisfying a Boolean predicate. -/
def countCube : {n : Nat} → (BoolVec n → Bool) → Nat
  | 0, p => if p (fun i => Fin.elim0 i) then 1 else 0
  | _ + 1, p => countCube (fun x => p (consBit false x)) +
                countCube (fun x => p (consBit true x))

theorem countCube_eq_zero_iff : {n : Nat} → (p : BoolVec n → Bool) →
    (countCube p = 0 ↔ ∀ x, p x = false)
  | 0, p => by
    simp only [countCube]
    constructor
    · intro h x; rw [boolVec_zero_eq x (fun i => Fin.elim0 i)]
      cases h0 : p (fun i => Fin.elim0 i) <;> simp_all
    · intro h; simp [h _]
  | _ + 1, p => by
    simp only [countCube]
    constructor
    · intro h x
      have h0 : countCube (fun y => p (consBit false y)) = 0 := by omega
      have h1 : countCube (fun y => p (consBit true y)) = 0 := by omega
      rw [← consBit_head_tail x]
      cases headBit x
      · exact (countCube_eq_zero_iff _).mp h0 (tailBits x)
      · exact (countCube_eq_zero_iff _).mp h1 (tailBits x)
    · intro h
      have h0 := (countCube_eq_zero_iff _).mpr (fun y => h (consBit false y))
      have h1 := (countCube_eq_zero_iff _).mpr (fun y => h (consBit true y))
      omega

theorem countCube_congr : {n : Nat} → {p q : BoolVec n → Bool} → (∀ x, p x = q x) →
    countCube p = countCube q
  | 0, _, _, h => by simp [countCube, h _]
  | _ + 1, _, _, h => by
    simp only [countCube]
    rw [countCube_congr (fun x => h (consBit false x)),
        countCube_congr (fun x => h (consBit true x))]

/-- Support size `|{x ∈ {0, 1}^n : f(x) ≠ 0}|`. -/
def supportSize {n : Nat} (f : BoolVec n → Int) : Nat :=
  countCube (fun x => decide (f x ≠ 0))

/-- Nisan-Szegedy / Schwartz-Zippel Hypercube Support Lower Bound (ALL `n, d : Nat`):
    Every nonzero `f : {0, 1}^n → ℤ` of Fourier degree `≤ d` satisfies `2^n ≤ 2^d · |supp(f)|`. -/
theorem schwartz_zippel_support : {n : Nat} → {f : BoolVec n → Int} → {d : Nat} →
    (∃ x, f x ≠ 0) → HasDegLe f d → 2 ^ n ≤ 2 ^ d * supportSize f
  | 0, f, d, ⟨x, hx⟩, _ => by
    unfold supportSize countCube
    rw [boolVec_zero_eq (fun i => Fin.elim0 i) x]
    simp only [hx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Nat.mul_one, Nat.pow_zero]
    exact Nat.pow_pos (by omega : 0 < 2)
  | n + 1, f, d, ⟨x, hx⟩, hdeg => by
    let f0 : BoolVec n → Int := fun y => f (consBit false y)
    let f1 : BoolVec n → Int := fun y => f (consBit true y)
    have hdeg0 : HasDegLe f0 d := by
      intro S hgt
      have hfalse := hdeg (consBit false S) (by simp [hgt])
      have htrue := hdeg (consBit true S) (by simp; omega)
      rw [walsh_consBit_false] at hfalse
      rw [walsh_consBit_true] at htrue
      change walsh f0 S + walsh f1 S = 0 at hfalse
      change walsh f0 S - walsh f1 S = 0 at htrue
      omega
    have hdeg1 : HasDegLe f1 d := by
      intro S hgt
      have hfalse := hdeg (consBit false S) (by simp [hgt])
      have htrue := hdeg (consBit true S) (by simp; omega)
      rw [walsh_consBit_false] at hfalse
      rw [walsh_consBit_true] at htrue
      change walsh f0 S + walsh f1 S = 0 at hfalse
      change walsh f0 S - walsh f1 S = 0 at htrue
      omega
    have hsupp_split : supportSize f = supportSize f0 + supportSize f1 := rfl
    by_cases h0z : countCube (fun y => decide (f0 y ≠ 0)) = 0
    · -- f0 is identically zero, so f1 is nonzero and f0 - f1 has degree ≤ d - 1
      have hf0_zero : ∀ y, f0 y = 0 := by
        intro y
        have h := (countCube_eq_zero_iff _).mp h0z y
        simpa using h
      have hf1_nz : ∃ y, f1 y ≠ 0 := by
        rw [← consBit_head_tail x] at hx
        cases hb : headBit x
        · rw [hb] at hx; exact absurd (hf0_zero (tailBits x)) hx
        · rw [hb] at hx; exact ⟨tailBits x, hx⟩
      cases d with
      | zero =>
        exfalso
        have hdiff0 : ∀ S, walsh (fun y => f0 y - f1 y) S = 0 := by
          intro S
          rw [walsh_sub, ← walsh_consBit_true]
          exact hdeg (consBit true S) (by simp; omega)
        have heq : ∀ y, f0 y - f1 y = 0 := by
          intro y
          have h := eq_of_walsh_eq (f := fun z => f0 z - f1 z) (g := fun _ => 0)
            (fun S => by rw [hdiff0 S, walsh_zero]) y
          exact h
        rcases hf1_nz with ⟨y, hy⟩
        have := heq y
        rw [hf0_zero y] at this
        omega
      | succ d' =>
        have hdeg_diff : HasDegLe (fun y => f0 y - f1 y) d' := by
          intro S hgt
          rw [walsh_sub, ← walsh_consBit_true]
          exact hdeg (consBit true S) (by simp; omega)
        have hnz_diff : ∃ y, f0 y - f1 y ≠ 0 := by
          rcases hf1_nz with ⟨y, hy⟩
          exact ⟨y, by rw [hf0_zero y]; omega⟩
        have ih := schwartz_zippel_support hnz_diff hdeg_diff
        have hsupp_eq : supportSize (fun y => f0 y - f1 y) = supportSize f1 := by
          apply countCube_congr
          intro y
          have hz := hf0_zero y
          by_cases hy : f1 y = 0 <;> simp [hz, hy]
        rw [hsupp_eq] at ih
        rw [hsupp_split, show supportSize f0 = 0 from h0z, Nat.zero_add, Nat.pow_succ, Nat.pow_succ]
        have hmul : 2 ^ d' * 2 * supportSize f1 = (2 ^ d' * supportSize f1) * 2 := by ac_rfl
        rw [hmul]
        exact Nat.mul_le_mul_right 2 ih
    · by_cases h1z : countCube (fun y => decide (f1 y ≠ 0)) = 0
      · -- f1 is identically zero, so f0 is nonzero and f0 - f1 has degree ≤ d - 1
        have hf1_zero : ∀ y, f1 y = 0 := by
          intro y
          have h := (countCube_eq_zero_iff _).mp h1z y
          simpa using h
        have hf0_nz : ∃ y, f0 y ≠ 0 := by
          rw [← consBit_head_tail x] at hx
          cases hb : headBit x
          · rw [hb] at hx; exact ⟨tailBits x, hx⟩
          · rw [hb] at hx; exact absurd (hf1_zero (tailBits x)) hx
        cases d with
        | zero =>
          exfalso
          have hdiff0 : ∀ S, walsh (fun y => f0 y - f1 y) S = 0 := by
            intro S
            rw [walsh_sub, ← walsh_consBit_true]
            exact hdeg (consBit true S) (by simp; omega)
          have heq : ∀ y, f0 y - f1 y = 0 := by
            intro y
            exact eq_of_walsh_eq (f := fun z => f0 z - f1 z) (g := fun _ => 0)
              (fun S => by rw [hdiff0 S, walsh_zero]) y
          rcases hf0_nz with ⟨y, hy⟩
          have := heq y
          rw [hf1_zero y] at this
          omega
        | succ d' =>
          have hdeg_diff : HasDegLe (fun y => f0 y - f1 y) d' := by
            intro S hgt
            rw [walsh_sub, ← walsh_consBit_true]
            exact hdeg (consBit true S) (by simp; omega)
          have hnz_diff : ∃ y, f0 y - f1 y ≠ 0 := by
            rcases hf0_nz with ⟨y, hy⟩
            exact ⟨y, by rw [hf1_zero y]; omega⟩
          have ih := schwartz_zippel_support hnz_diff hdeg_diff
          have hsupp_eq : supportSize (fun y => f0 y - f1 y) = supportSize f0 := by
            apply countCube_congr
            intro y
            have hz := hf1_zero y
            by_cases hy : f0 y = 0 <;> simp [hz, hy]
          rw [hsupp_eq] at ih
          have hf1_eq0 : supportSize f1 = 0 := h1z
          rw [hsupp_split, hf1_eq0, Nat.add_zero (supportSize f0), Nat.pow_succ, Nat.pow_succ]
          have hmul : 2 ^ d' * 2 * supportSize f0 = (2 ^ d' * supportSize f0) * 2 := by ac_rfl
          rw [hmul]
          exact Nat.mul_le_mul_right 2 ih
      · -- Both f0 and f1 are nonzero
        have hnz0 : ∃ y, f0 y ≠ 0 := by
          rcases exists_eq_maxCube (fun y => if f0 y = 0 then 0 else 1) with ⟨y0, hy0⟩
          refine ⟨y0, ?_⟩
          intro hz
          have hmax0 : maxCube (fun y => if f0 y = 0 then 0 else 1) = 0 := by
            rw [← hy0]; simp [hz]
          apply h0z
          rw [countCube_eq_zero_iff]
          intro y
          have hle := le_maxCube (fun z => if f0 z = 0 then 0 else 1) y
          rw [hmax0] at hle
          by_cases hfy : f0 y = 0
          · simp [hfy]
          · simp [hfy] at hle
        have hnz1 : ∃ y, f1 y ≠ 0 := by
          rcases exists_eq_maxCube (fun y => if f1 y = 0 then 0 else 1) with ⟨y1, hy1⟩
          refine ⟨y1, ?_⟩
          intro hz
          have hmax0 : maxCube (fun y => if f1 y = 0 then 0 else 1) = 0 := by
            rw [← hy1]; simp [hz]
          apply h1z
          rw [countCube_eq_zero_iff]
          intro y
          have hle := le_maxCube (fun z => if f1 z = 0 then 0 else 1) y
          rw [hmax0] at hle
          by_cases hfy : f1 y = 0
          · simp [hfy]
          · simp [hfy] at hle
        have ih0 := schwartz_zippel_support hnz0 hdeg0
        have ih1 := schwartz_zippel_support hnz1 hdeg1
        rw [hsupp_split, Nat.mul_add, Nat.pow_succ]
        omega

/-- Degree-Support Lower Bound: `2^n ≤ 2^(deg(f)) · |supp(f)|` for all nonzero `f`. -/
theorem deg_ge_log_support {n : Nat} {f : BoolVec n → Int} (hnz : ∃ x, f x ≠ 0) :
    2 ^ n ≤ 2 ^ (fourierDeg f) * supportSize f :=
  schwartz_zippel_support hnz (hasDegLe_fourierDeg f)

/-- Degree-Support Lower Bound for Boolean `{±1}` functions:
    `2^n ≤ 2^(deg(f)) · |{x : f(x) = 1}|` whenever `f` takes value `1` at least once. -/
theorem deg_ge_log_support_boolean {n : Nat} {f : BoolVec n → Int}
    (hf : IsBooleanPM f) (h1 : ∃ x, f x = 1) :
    2 ^ n ≤ 2 ^ (fourierDeg f) * countCube (fun x => decide (f x = 1)) := by
  rcases h1 with ⟨x1, hx1⟩
  let g : BoolVec n → Int := fun x => f x + 1
  have hdeg : HasDegLe g (fourierDeg f) := by
    intro S hgt
    rw [walsh_add, walsh_const]
    have hne : S ≠ zeroVec := by
      intro hz; rw [hz, weight_zeroVec] at hgt
      exact Nat.not_lt_zero (fourierDeg f) hgt
    simp [hne, hasDegLe_fourierDeg f S hgt]
  have hnz : ∃ x, g x ≠ 0 := ⟨x1, by simp [g, hx1]⟩
  have hsz := schwartz_zippel_support hnz hdeg
  have hsupp : supportSize g = countCube (fun x => decide (f x = 1)) := by
    apply countCube_congr
    intro x
    rcases hf x with hx | hx <;> simp [g, hx]
  rwa [hsupp] at hsz

end BooleanComplexityQuartet
