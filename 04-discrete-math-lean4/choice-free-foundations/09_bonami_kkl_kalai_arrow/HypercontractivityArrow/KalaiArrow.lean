-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import HypercontractivityArrow.BonamiHypercontractivity

/-!
# Theorem 4: Gil Kalai's Quantitative Arrow's Impossibility Theorem (GAFA 2002)
# for All `n : Nat` Voters

100% choice-free, `Init`-only Lean 4 formalization over exact rationals (`Q`):
- Exact 6^n uniform transitive 3-candidate election expectation `condorcetExp3`
- Exact 3-rule and 1-rule Kalai Fourier formulas for all `n : Nat`
- Constructive level-1 dictator characterization `W_1(f) = 1 ↔ f = ±x_i`
- Sharp quantitative Condorcet gap `1 - NAE_3(f) ≥ (2 / 9) * (1 - W_1(f))`
- Exact Arrow's Impossibility Theorem (with and without unanimity)
- Formal sharpness witnesses (`maj3`, `parity3`) attaining `2 / 9` with equality.
-/

namespace HypercontractivityArrow

open DyadicTree

/-! ## Boolean Functions and Dictatorships -/

/-- A function `f : {-1, +1}^n → Q` is Boolean if every leaf is `+1` or `-1`. -/
def IsBoolean : {n : Nat} → DyadicTree n → Prop
  | 0, .leaf v => v = 1 ∨ v = -1
  | _ + 1, .branch a b => IsBoolean a ∧ IsBoolean b

theorem IsBoolean.sq_eq_const_one : {n : Nat} → {f : DyadicTree n} →
    IsBoolean f → sq f = const n 1
  | 0, .leaf v, hv => by
      cases hv with
      | inl h1 => subst h1; simp only [sq, mul, const, leaf.injEq]; rat_decide
      | inr hm1 => subst hm1; simp only [sq, mul, const, leaf.injEq]; rat_decide
  | _ + 1, .branch a b, hab => by
      change DyadicTree.branch (sq a) (sq b) = DyadicTree.branch (const _ 1) (const _ 1)
      rw [IsBoolean.sq_eq_const_one hab.1, IsBoolean.sq_eq_const_one hab.2]

theorem IsBoolean.E_sq_eq_one {n : Nat} {f : DyadicTree n} (hf : IsBoolean f) :
    E (sq f) = 1 := by
  rw [hf.sq_eq_const_one, E_const]

theorem IsBoolean.sum_fourier_sq_eq_one {n : Nat} {f : DyadicTree n} (hf : IsBoolean f) :
    sumTree (sq (fourier f)) = 1 := by
  rw [← parseval_all_n, hf.E_sq_eq_one]

theorem IsBoolean.evalPt_mem : {n : Nat} → {f : DyadicTree n} → IsBoolean f →
    ∀ x : CubePt n, evalPt f x = 1 ∨ evalPt f x = -1
  | 0, .leaf _, hv, .nil => hv
  | _ + 1, .branch _ _, hab, .cons b rest => by
      cases b
      · exact IsBoolean.evalPt_mem hab.2 rest
      · exact IsBoolean.evalPt_mem hab.1 rest

/-- The `i`-th coordinate dictator (`s = true`, `f(x) = x_i`) or
    anti-dictator (`s = false`, `f(x) = -x_i`). -/
def dictator : {n : Nat} → Fin n → Bool → DyadicTree n
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, true => .branch (const n 1) (const n (-1))
  | n + 1, ⟨0, _⟩, false => .branch (const n (-1)) (const n 1)
  | _ + 1, ⟨k + 1, hk⟩, s =>
      let sub := dictator ⟨k, Nat.lt_of_succ_lt_succ hk⟩ s
      .branch sub sub

/-- Predicate asserting `f` is a dictatorship (`+x_i`) or anti-dictatorship (`-x_i`). -/
def IsDictatorOrAnti {n : Nat} (f : DyadicTree n) : Prop :=
  ∃ (i : Fin n) (s : Bool), f = dictator i s

theorem const_isBoolean (c : Q) (hc : c = 1 ∨ c = -1) : (n : Nat) → IsBoolean (const n c)
  | 0 => hc
  | n + 1 => ⟨const_isBoolean c hc n, const_isBoolean c hc n⟩

theorem dictator_isBoolean : {n : Nat} → (i : Fin n) → (s : Bool) → IsBoolean (dictator i s)
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, true => ⟨const_isBoolean 1 (Or.inl rfl) n, const_isBoolean (-1) (Or.inr rfl) n⟩
  | n + 1, ⟨0, _⟩, false => ⟨const_isBoolean (-1) (Or.inr rfl) n, const_isBoolean 1 (Or.inl rfl) n⟩
  | _ + 1, ⟨k + 1, hk⟩, s =>
      ⟨dictator_isBoolean ⟨k, Nat.lt_of_succ_lt_succ hk⟩ s,
       dictator_isBoolean ⟨k, Nat.lt_of_succ_lt_succ hk⟩ s⟩

theorem evalPt_dictator_allTrue : {n : Nat} → (i : Fin n) → (s : Bool) →
    evalPt (dictator i s) (CubePt.allTrue n) = if s then 1 else -1
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, true => by simp [dictator, CubePt.allTrue, evalPt, evalPt_const]
  | n + 1, ⟨0, _⟩, false => by simp [dictator, CubePt.allTrue, evalPt, evalPt_const]
  | _ + 1, ⟨k + 1, hk⟩, s => by
      simp [dictator, CubePt.allTrue, evalPt]
      exact evalPt_dictator_allTrue ⟨k, Nat.lt_of_succ_lt_succ hk⟩ s

/-! ## Exact Level-1 Dictator Characterization (`W_1(f) = 1 ↔ f = ±x_i`) -/

private theorem fourier_const_zero : (n : Nat) → fourier (const n 0) = const n 0
  | 0 => rfl
  | n + 1 => by
      have hadd : add (const n 0) (const n 0) = const n 0 := by
        apply ext_evalPt; intro x; simp [evalPt_add, evalPt_const, Q.add_zero]
      have hsub : sub (const n 0) (const n 0) = const n 0 := by
        apply ext_evalPt; intro x; simp [evalPt_sub, evalPt_const, Q.sub_self]
      have hhalf : half (const n 0) = const n 0 := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (p : CubePt m), evalPt (half (const m 0)) p = 0 := by
          intro m p
          induction m with
          | zero => cases p; change (1 / 2 : Q) * 0 = 0; rat_decide
          | succ m ih => cases p with | cons b r => cases b <;> simp [half, smul, const, evalPt] <;> exact ih r
        rw [aux, evalPt_const]
      change DyadicTree.branch (fourier (half (add (const n 0) (const n 0))))
                               (fourier (half (sub (const n 0) (const n 0)))) =
             DyadicTree.branch (const n 0) (const n 0)
      rw [hadd, hsub, hhalf, fourier_const_zero n]

private theorem levelSum_const_zero (k : Nat) : (n : Nat) → levelSum k (const n 0) = 0
  | 0 => by simp [const, levelSum]
  | n + 1 => by
      cases k with
      | zero => exact levelSum_const_zero 0 n
      | succ k' => simp [const, levelSum, levelSum_const_zero (k' + 1) n, levelSum_const_zero k' n, Q.add_zero]

private theorem sq_const (c : Q) : (n : Nat) → sq (const n c) = const n (c * c)
  | 0 => rfl
  | n + 1 => by
      change DyadicTree.branch (sq (const n c)) (sq (const n c)) =
        DyadicTree.branch (const n (c * c)) (const n (c * c))
      rw [sq_const c n]

private theorem levelSum_zero_fourier_sq_const (c : Q) (n : Nat) :
    levelSum 0 (sq (fourier (const n c))) = c * c := by
  rw [levelSum_zero_eq_leafZero, leafZero_sq, leafZero_fourier, E_const]

theorem dictator_fourierWeight_one : {n : Nat} → (i : Fin n) → (s : Bool) →
    fourierWeight (dictator i s) 1 = 1
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, true => by
      have hadd : half (add (const n 1) (const n (-1))) = const n 0 := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (t : DyadicTree m) (p : CubePt m), evalPt (half t) p = evalPt t p / 2 := by
          intro m t p; induction m with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        rw [aux, evalPt_add, evalPt_const, evalPt_const, evalPt_const]; rat_decide
      have hsub : half (sub (const n 1) (const n (-1))) = const n 1 := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (t : DyadicTree m) (p : CubePt m), evalPt (half t) p = evalPt t p / 2 := by
          intro m t p; induction m with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        rw [aux, evalPt_sub, evalPt_const, evalPt_const]; rat_decide
      change levelSum 1 (sq (fourier (half (add (const n 1) (const n (-1)))))) +
             levelSum 0 (sq (fourier (half (sub (const n 1) (const n (-1)))))) = 1
      rw [hadd, hsub, fourier_const_zero, sq_const, show (0 : Q) * 0 = 0 by rat_decide,
          levelSum_const_zero, levelSum_zero_fourier_sq_const]
      rat_decide
  | n + 1, ⟨0, _⟩, false => by
      have hadd : half (add (const n (-1)) (const n 1)) = const n 0 := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (t : DyadicTree m) (p : CubePt m), evalPt (half t) p = evalPt t p / 2 := by
          intro m t p; induction m with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        rw [aux, evalPt_add, evalPt_const, evalPt_const, evalPt_const]; rat_decide
      have hsub : half (sub (const n (-1)) (const n 1)) = const n (-1) := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (t : DyadicTree m) (p : CubePt m), evalPt (half t) p = evalPt t p / 2 := by
          intro m t p; induction m with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        rw [aux, evalPt_sub, evalPt_const, evalPt_const]; rat_decide
      change levelSum 1 (sq (fourier (half (add (const n (-1)) (const n 1))))) +
             levelSum 0 (sq (fourier (half (sub (const n (-1)) (const n 1))))) = 1
      rw [hadd, hsub, fourier_const_zero, sq_const, show (0 : Q) * 0 = 0 by rat_decide,
          levelSum_const_zero, levelSum_zero_fourier_sq_const]
      rat_decide
  | n + 1, ⟨k + 1, hk⟩, s => by
      let d := dictator ⟨k, Nat.lt_of_succ_lt_succ hk⟩ s
      have hadd : half (add d d) = d := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (t : DyadicTree m) (p : CubePt m), evalPt (half t) p = evalPt t p / 2 := by
          intro m t p; induction m with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        rw [aux, evalPt_add, rat_add_div, rat_half_add_half]
      have hsub : half (sub d d) = const n 0 := by
        apply ext_evalPt; intro x
        have aux : ∀ {m : Nat} (t : DyadicTree m) (p : CubePt m), evalPt (half t) p = evalPt t p / 2 := by
          intro m t p; induction m with
          | zero => cases t; cases p; simp [half, smul, evalPt, ← rat_div_two_eq_mul_half]
          | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [half, smul, evalPt] <;> exact ih _ _
        rw [aux, evalPt_sub, Q.sub_self, evalPt_const]; rat_decide
      change levelSum 1 (sq (fourier (half (add d d)))) +
             levelSum 0 (sq (fourier (half (sub d d)))) = 1
      rw [hadd, hsub, fourier_const_zero]
      change fourierWeight d 1 + levelSum 0 (sq (const n 0)) = 1
      rw [dictator_fourierWeight_one ⟨k, Nat.lt_of_succ_lt_succ hk⟩ s,
          sq_const, show (0 : Q) * 0 = 0 by rat_decide, levelSum_const_zero, Q.add_zero]

/-- Sum of all leaves at degrees `≠ 1`: `∑_{|S| ≠ 1} c(S)`. -/
def nonDeg1Sum : {n : Nat} → DyadicTree n → Q
  | 0, .leaf v => v
  | _ + 1, .branch a b => nonDeg1Sum a + (sumTree b - leafZero b)

/-- Sum of all leaves at degrees `≥ 1`: `∑_{|S| ≥ 1} c(S)`. -/
def posDegSum : {n : Nat} → DyadicTree n → Q
  | 0, .leaf _ => 0
  | _ + 1, .branch a b => posDegSum a + sumTree b

private theorem posDegSum_eq_sumTree_sub_leafZero : {n : Nat} → (c : DyadicTree n) →
    posDegSum c = sumTree c - leafZero c
  | 0, .leaf v => by simp [posDegSum, sumTree, leafZero, Q.sub_self]
  | _ + 1, .branch a b => by
      simp only [posDegSum, sumTree, leafZero, posDegSum_eq_sumTree_sub_leafZero a]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc (sumTree a),
          Q.add_comm (-leafZero a) (sumTree b), ← Q.add_assoc]

private theorem posDegSum_nonneg : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → 0 ≤ posDegSum c
  | 0, .leaf _, _ => Q.le_refl
  | _ + 1, .branch _ _, hab => rat_add_nonneg (posDegSum_nonneg hab.1) (sumTree_nonneg hab.2)

private theorem nonDeg1Sum_nonneg : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → 0 ≤ nonDeg1Sum c
  | 0, .leaf _, h => h
  | _ + 1, .branch _ b, hab => by
      simp only [nonDeg1Sum, ← posDegSum_eq_sumTree_sub_leafZero b]
      exact rat_add_nonneg (nonDeg1Sum_nonneg hab.1) (posDegSum_nonneg hab.2)

private theorem sumTree_eq_levelSum1_add_nonDeg1Sum : {n : Nat} → (c : DyadicTree n) →
    sumTree c = levelSum 1 c + nonDeg1Sum c
  | 0, .leaf v => by simp [sumTree, levelSum, nonDeg1Sum, Q.zero_add]
  | _ + 1, .branch a b => by
      simp only [sumTree, levelSum, nonDeg1Sum, levelSum_zero_eq_leafZero]
      rw [sumTree_eq_levelSum1_add_nonDeg1Sum a]
      rw [Q.add_assoc (levelSum 1 a) (leafZero b),
          ← Q.add_assoc (leafZero b) (nonDeg1Sum a),
          Q.add_comm (leafZero b) (nonDeg1Sum a),
          Q.add_assoc (nonDeg1Sum a) (leafZero b),
          Q.add_comm (leafZero b) (sumTree b - leafZero b),
          Q.sub_add_cancel, ← Q.add_assoc]

private theorem sumTree_eq_zero_iff_evalSub : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → (sumTree c = 0 ↔ ∀ S : CubePt n, evalSub c S = 0)
  | 0, .leaf _, _ => ⟨fun h S => by cases S; exact h, fun h => h .nil⟩
  | _ + 1, .branch a b, hab => by
      have ha := hab.1; have hb := hab.2
      constructor
      · intro h S
        obtain ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg (sumTree_nonneg ha) (sumTree_nonneg hb) h
        cases S with
        | cons bit rest =>
          cases bit
          · exact (sumTree_eq_zero_iff_evalSub ha).mp h1 rest
          · exact (sumTree_eq_zero_iff_evalSub hb).mp h2 rest
      · intro h
        have h1 := (sumTree_eq_zero_iff_evalSub ha).mpr (fun S => by simpa [evalSub] using h (.cons false S))
        have h2 := (sumTree_eq_zero_iff_evalSub hb).mpr (fun S => by simpa [evalSub] using h (.cons true S))
        simp [sumTree, h1, h2, Q.add_zero]

private theorem posDegSum_eq_zero_iff : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → (posDegSum c = 0 ↔ ∀ S : CubePt n, 0 < S.weight → evalSub c S = 0)
  | 0, .leaf _, _ => ⟨fun _ S hS => by cases S; simp [CubePt.weight] at hS, fun _ => rfl⟩
  | _ + 1, .branch a b, hab => by
      have ha := hab.1; have hb := hab.2
      constructor
      · intro h S hS
        obtain ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg (posDegSum_nonneg ha) (sumTree_nonneg hb) h
        cases S with
        | cons bit rest =>
          cases bit
          · simp only [CubePt.weight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
            exact (posDegSum_eq_zero_iff ha).mp h1 rest hS
          · exact (sumTree_eq_zero_iff_evalSub hb).mp h2 rest
      · intro h
        have h1 := (posDegSum_eq_zero_iff ha).mpr fun S hS => by
          simpa [evalSub] using h (.cons false S) (by simpa [CubePt.weight] using hS)
        have h2 := (sumTree_eq_zero_iff_evalSub hb).mpr fun S => by
          simpa [evalSub] using h (.cons true S) (by simp [CubePt.weight]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 S.weight))
        simp [posDegSum, h1, h2, Q.add_zero]

private theorem nonDeg1Sum_eq_zero_iff : {n : Nat} → {c : DyadicTree n} →
    AllNonneg c → (nonDeg1Sum c = 0 ↔ ∀ S : CubePt n, S.weight ≠ 1 → evalSub c S = 0)
  | 0, .leaf _, _ => ⟨fun h S _ => by cases S; exact h, fun h => h .nil (by decide)⟩
  | _ + 1, .branch a b, hab => by
      have ha := hab.1; have hb := hab.2
      simp only [nonDeg1Sum, ← posDegSum_eq_sumTree_sub_leafZero b]
      constructor
      · intro h S hS
        obtain ⟨h1, h2⟩ := rat_add_eq_zero_of_nonneg (nonDeg1Sum_nonneg ha) (posDegSum_nonneg hb) h
        cases S with
        | cons bit rest =>
          cases bit
          · simp only [CubePt.weight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hS
            exact (nonDeg1Sum_eq_zero_iff ha).mp h1 rest hS
          · simp only [CubePt.weight, ↓reduceIte] at hS
            have hpos : 0 < rest.weight := Nat.pos_of_ne_zero (fun h0 => hS (by rw [h0]))
            exact (posDegSum_eq_zero_iff hb).mp h2 rest hpos
      · intro h
        have h1 := (nonDeg1Sum_eq_zero_iff ha).mpr fun S hS => by
          simpa [evalSub] using h (.cons false S) (by simpa [CubePt.weight] using hS)
        have h2 := (posDegSum_eq_zero_iff hb).mpr fun S hS => by
          simpa [evalSub] using h (.cons true S) (by
            simp only [CubePt.weight, ↓reduceIte]
            intro heq
            have h0 : S.weight = 0 := by
              have h1 : 1 + S.weight = 1 + 0 := heq
              exact Nat.add_left_cancel h1
            rw [h0] at hS
            exact Nat.lt_irrefl 0 hS)
        simp [h1, h2, Q.add_zero]

private theorem const_of_fourier_deg0 : {n : Nat} → (h : DyadicTree n) →
    (∀ S : CubePt n, 0 < S.weight → evalSub (fourier h) S = 0) →
    h = const n (E h)
  | 0, .leaf v, _ => rfl
  | n + 1, .branch hi lo, hdeg => by
      let g := half (add hi lo)
      let d := half (sub hi lo)
      have hd0 : ∀ S : CubePt n, evalSub (fourier d) S = 0 := fun S => by
        simpa [fourier, evalSub] using hdeg (.cons true S) (by simp [CubePt.weight]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 S.weight))
      have hd_zero : d = const n 0 := by
        have hf : fourier d = fourier (const n 0) := by
          rw [fourier_const_zero]
          apply ext_evalSub
          intro S
          rw [hd0 S]
          have aux : ∀ {m : Nat} (q : CubePt m), evalSub (const m 0) q = 0 := by
            intro m q; induction m with
            | zero => cases q; rfl
            | succ m ih => cases q with | cons b r => cases b <;> simp [const, evalSub] <;> exact ih r
          rw [aux]
        have hinv := congrArg invFourier hf
        rwa [invFourier_fourier, invFourier_fourier] at hinv
      have hg_deg0 : ∀ S : CubePt n, 0 < S.weight → evalSub (fourier g) S = 0 := fun S hS => by
        simpa [fourier, evalSub] using hdeg (.cons false S) (by simpa [CubePt.weight] using hS)
      have hg_const : g = const n (E g) := const_of_fourier_deg0 g hg_deg0
      have hhi : hi = const n (E g) := by
        have := (add_half_sub_half hi lo).symm
        change hi = add g d at this
        rw [this, hg_const, hd_zero]
        apply ext_evalPt; intro x; simp [evalPt_add, evalPt_const, Q.add_zero, E_const]
      have hlo : lo = const n (E g) := by
        have := (sub_half_sub_half hi lo).symm
        change lo = sub g d at this
        rw [this, hg_const, hd_zero]
        apply ext_evalPt; intro x; simp [evalPt_sub, evalPt_const, rat_sub_zero, E_const]
      have hE : E (.branch hi lo) = E g := by
        simp only [E, hhi, hlo, E_const, rat_add_div, rat_half_add_half]
      rw [hE, hhi, hlo]; rfl

private theorem boolean_deg1_only_is_dictator : {n : Nat} → {f : DyadicTree n} →
    IsBoolean f → (∀ S : CubePt n, S.weight ≠ 1 → evalSub (fourier f) S = 0) →
    IsDictatorOrAnti f
  | 0, .leaf v, hv, hdeg => by
      have hv0 : v = 0 := hdeg .nil (by decide)
      rw [hv0] at hv
      cases hv with
      | inl h => exact False.elim ((by rat_decide : (0 : Q) ≠ 1) h)
      | inr h => exact False.elim ((by rat_decide : (0 : Q) ≠ -1) h)
  | n + 1, .branch hi lo, hbo, hdeg => by
      have hhi_b := hbo.1; have hlo_b := hbo.2
      let g := half (add hi lo)
      let h := half (sub hi lo)
      have hhi_eq : hi = add g h := (add_half_sub_half hi lo).symm
      have hlo_eq : lo = sub g h := (sub_half_sub_half hi lo).symm
      have hh_deg0 : ∀ S : CubePt n, 0 < S.weight → evalSub (fourier h) S = 0 := fun S hS => by
        simpa [fourier, evalSub] using hdeg (.cons true S) (by
          simp only [CubePt.weight, ↓reduceIte]
          intro heq
          have h0 : S.weight = 0 := Nat.add_left_cancel (show 1 + S.weight = 1 + 0 from heq)
          rw [h0] at hS
          exact Nat.lt_irrefl 0 hS)
      let c := E h
      have hh_const : h = const n c := const_of_fourier_deg0 h hh_deg0
      have hg_deg1 : ∀ S : CubePt n, S.weight ≠ 1 → evalSub (fourier g) S = 0 := fun S hS => by
        simpa [fourier, evalSub] using hdeg (.cons false S) (by simpa [CubePt.weight] using hS)
      have hhi_pt : ∀ x : CubePt n, evalPt g x + c = 1 ∨ evalPt g x + c = -1 := by
        intro x
        have hm := hhi_b.evalPt_mem x
        rwa [hhi_eq, hh_const, evalPt_add, evalPt_const] at hm
      have hlo_pt : ∀ x : CubePt n, evalPt g x - c = 1 ∨ evalPt g x - c = -1 := by
        intro x
        have hm := hlo_b.evalPt_mem x
        rwa [hlo_eq, hh_const, evalPt_sub, evalPt_const] at hm
      have hc_cases : c = 0 ∨ c = 1 ∨ c = -1 := by
        have hp := hhi_pt (CubePt.allTrue n)
        have hm := hlo_pt (CubePt.allTrue n)
        let u := evalPt g (CubePt.allTrue n)
        have hc_id : c = ((u + c) - (u - c)) / 2 := by
          have hdiff : (u + c) - (u - c) = c + c := by
            rw [Q.sub_eq_add_neg (u + c), Q.sub_eq_add_neg u c, Q.neg_add, Q.neg_neg,
                Q.add_comm u c, Q.add_assoc c u, ← Q.add_assoc u (-u),
                Q.add_neg_cancel, Q.zero_add]
          rw [hdiff, rat_add_div, rat_half_add_half]
        rcases hp with h1 | h1 <;> rcases hm with h2 | h2
        · left; rw [hc_id, h1, h2]; rat_decide
        · right; left; rw [hc_id, h1, h2]; rat_decide
        · right; right; rw [hc_id, h1, h2]; rat_decide
        · left; rw [hc_id, h1, h2]; rat_decide
      rcases hc_cases with hc0 | hc1 | hcm1
      · have hhi_g : hi = g := by
          apply ext_evalPt; intro x
          rw [hhi_eq, hh_const, hc0, evalPt_add, evalPt_const, Q.add_zero]
        have hlo_g : lo = g := by
          apply ext_evalPt; intro x
          rw [hlo_eq, hh_const, hc0, evalPt_sub, evalPt_const, rat_sub_zero]
        have hg_b : IsBoolean g := hhi_g ▸ hhi_b
        obtain ⟨i, s, hgd⟩ := boolean_deg1_only_is_dictator hg_b hg_deg1
        refine ⟨i.succ, s, ?_⟩
        rw [hhi_g, hlo_g, hgd]
        cases i with
        | mk k hk => rfl
      · have hg0 : g = const n 0 := by
          apply ext_evalPt; intro x
          rw [evalPt_const]
          have hp := hhi_pt x
          have hm := hlo_pt x
          rw [hc1] at hp hm
          let u := evalPt g x
          change u = 0
          have hu_id : u = ((u + 1) + (u - 1)) / 2 := by
            have hsum : (u + 1) + (u - 1) = u + u := by
              rw [Q.sub_eq_add_neg, Q.add_assoc u 1, ← Q.add_assoc 1 u,
                  Q.add_comm 1 u, Q.add_assoc u 1, Q.add_neg_cancel, Q.add_zero]
            rw [hsum, rat_add_div, rat_half_add_half]
          have himp : (u + 1) - (u - 1) = 2 := by
            have hd : (u + 1) - (u - 1) = (1 : Q) + 1 := by
              rw [Q.sub_eq_add_neg (u + 1), Q.sub_eq_add_neg u 1, Q.neg_add, Q.neg_neg,
                  Q.add_comm u 1, Q.add_assoc 1 u, ← Q.add_assoc u (-u),
                  Q.add_neg_cancel, Q.zero_add]
            rw [hd]; rat_decide
          rcases hp with h1 | h1 <;> rcases hm with h2 | h2
          · rw [h1, h2] at himp; exact False.elim ((by rat_decide : (1 : Q) - 1 ≠ 2) himp)
          · rw [hu_id, h1, h2]; rat_decide
          · rw [h1, h2] at himp; exact False.elim ((by rat_decide : (-1 : Q) - 1 ≠ 2) himp)
          · rw [h1, h2] at himp; exact False.elim ((by rat_decide : (-1 : Q) - (-1) ≠ 2) himp)
        have hhi_1 : hi = const n 1 := by
          apply ext_evalPt; intro x
          rw [hhi_eq, hg0, hh_const, hc1, evalPt_add, evalPt_const, evalPt_const,
              Q.zero_add]
        have hlo_m1 : lo = const n (-1) := by
          apply ext_evalPt; intro x
          rw [hlo_eq, hg0, hh_const, hc1, evalPt_sub, evalPt_const, evalPt_const, evalPt_const]
          rat_decide
        refine ⟨⟨0, Nat.zero_lt_succ n⟩, true, ?_⟩
        rw [hhi_1, hlo_m1]; rfl
      · have hg0 : g = const n 0 := by
          apply ext_evalPt; intro x
          rw [evalPt_const]
          have hp := hhi_pt x
          have hm := hlo_pt x
          rw [hcm1] at hp hm
          let u := evalPt g x
          change u = 0
          have hu_id : u = ((u + (-1)) + (u - (-1))) / 2 := by
            have hsum : (u + (-1)) + (u - (-1)) = u + u := by
              rw [Q.sub_eq_add_neg, Q.neg_neg, Q.add_assoc u (-1),
                  ← Q.add_assoc (-1) u, Q.add_comm (-1) u, Q.add_assoc u (-1),
                  Q.neg_add_cancel, Q.add_zero]
            rw [hsum, rat_add_div, rat_half_add_half]
          have himp : (u + (-1)) - (u - (-1)) = -2 := by
            have hd : (u + (-1)) - (u - (-1)) = (-1 : Q) + (-1) := by
              rw [Q.sub_eq_add_neg (u + (-1)), Q.sub_eq_add_neg u (-1), Q.neg_neg,
                  Q.neg_add, Q.add_comm u (-1), Q.add_assoc (-1) u,
                  ← Q.add_assoc u (-u), Q.add_neg_cancel, Q.zero_add]
            rw [hd]; rat_decide
          rcases hp with h1 | h1 <;> rcases hm with h2 | h2
          · rw [h1, h2] at himp; exact False.elim ((by rat_decide : (1 : Q) - 1 ≠ -2) himp)
          · rw [h1, h2] at himp; exact False.elim ((by rat_decide : (1 : Q) - (-1) ≠ -2) himp)
          · rw [hu_id, h1, h2]; rat_decide
          · rw [h1, h2] at himp; exact False.elim ((by rat_decide : (-1 : Q) - (-1) ≠ -2) himp)
        have hhi_m1 : hi = const n (-1) := by
          apply ext_evalPt; intro x
          rw [hhi_eq, hg0, hh_const, hcm1, evalPt_add, evalPt_const, evalPt_const,
              Q.zero_add]
        have hlo_1 : lo = const n 1 := by
          apply ext_evalPt; intro x
          rw [hlo_eq, hg0, hh_const, hcm1, evalPt_sub, evalPt_const, evalPt_const, evalPt_const]
          rat_decide
        refine ⟨⟨0, Nat.zero_lt_succ n⟩, false, ?_⟩
        rw [hhi_m1, hlo_1]; rfl

/-- **Theorem 4a (Exact Level-1 Dictator Characterization for all `n : Nat`)**:
    A Boolean function `f : {-1, +1}^n → {-1, +1}` has `W_1(f) = 1`
    if and only if `f` is a dictatorship (`+x_i`) or anti-dictatorship (`-x_i`). -/
theorem dictator_iff_weight1_eq_one {n : Nat} {f : DyadicTree n} (hf : IsBoolean f) :
    fourierWeight f 1 = 1 ↔ IsDictatorOrAnti f := by
  constructor
  · intro hw1
    have hsum : sumTree (sq (fourier f)) = 1 := hf.sum_fourier_sq_eq_one
    rw [sumTree_eq_levelSum1_add_nonDeg1Sum] at hsum
    change fourierWeight f 1 + nonDeg1Sum (sq (fourier f)) = 1 at hsum
    rw [hw1] at hsum
    have hnd0 : nonDeg1Sum (sq (fourier f)) = 0 := by
      have h1 := congrArg (fun x => x - 1) hsum
      simp only [Q.sub_self] at h1
      rw [Q.add_comm, Q.add_sub_cancel] at h1
      exact h1
    have hall := (nonDeg1Sum_eq_zero_iff (sq_allNonneg _)).mp hnd0
    have hdeg1 : ∀ S : CubePt n, S.weight ≠ 1 → evalSub (fourier f) S = 0 := by
      intro S hS
      have hsq := hall S hS
      rw [evalSub_sq] at hsq
      exact (rat_sq_eq_zero_iff _).mp hsq
    exact boolean_deg1_only_is_dictator hf hdeg1
  · rintro ⟨i, s, rfl⟩
    exact dictator_fourierWeight_one i s

/-! ## Exact 6^n Condorcet Election Distribution & Kalai's Fourier Identity -/

/-- Exact uniform expectation over all `6^n` transitive 3-candidate voter profiles:
    each voter `i` picks one of the 6 non-all-equal triples
    `(+,+,-), (+,-,-), (-,+,-), (-,+,+), (+,-,+), (-,-,+)` with probability `1/6`. -/
def condorcetExp3 (Φ : Q → Q → Q → Q) :
    {n : Nat} → DyadicTree n → DyadicTree n → DyadicTree n → Q
  | 0, .leaf a, .leaf b, .leaf c => Φ a b c
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 =>
      (condorcetExp3 Φ fx1 fy1 fz0 +
       condorcetExp3 Φ fx1 fy0 fz0 +
       condorcetExp3 Φ fx0 fy1 fz0 +
       condorcetExp3 Φ fx0 fy1 fz1 +
       condorcetExp3 Φ fx1 fy0 fz1 +
       condorcetExp3 Φ fx0 fy0 fz1) / 6

/-- Exact algebraic Not-All-Equal-3 indicator on `{-1, +1}^3`. -/
def nae3 (a b c : Q) : Q :=
  (3 - a * b - b * c - c * a) / 4

/-- Verify `nae3` is the exact `{0, 1}` indicator of transitivity on `{-1, +1}^3`. -/
theorem nae3_eq_indicator {a b c : Q}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    nae3 a b c = if (a = b ∧ b = c) then 0 else 1 := by
  have h1m1 : (1 : Q) ≠ -1 := by rat_decide
  have hm11 : (-1 : Q) ≠ 1 := by rat_decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [nae3, h1m1, hm11, and_true, and_false, ↓reduceIte] <;>
    rat_decide

/-- Exact probability (fraction of the `6^n` transitive voter profiles) that the
    pairwise voting rule `f` produces a transitive (Condorcet-cycle-free) outcome. -/
def condorcetProbRational {n : Nat} (f : DyadicTree n) : Q :=
  condorcetExp3 nae3 f f f

private theorem condorcetExp3_const (c : Q) : {n : Nat} → (fx fy fz : DyadicTree n) →
    condorcetExp3 (fun _ _ _ => c) fx fy fz = c
  | 0, .leaf _, .leaf _, .leaf _ => rfl
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 => by
      change (condorcetExp3 (fun _ _ _ => c) fx1 fy1 fz0 +
              condorcetExp3 (fun _ _ _ => c) fx1 fy0 fz0 +
              condorcetExp3 (fun _ _ _ => c) fx0 fy1 fz0 +
              condorcetExp3 (fun _ _ _ => c) fx0 fy1 fz1 +
              condorcetExp3 (fun _ _ _ => c) fx1 fy0 fz1 +
              condorcetExp3 (fun _ _ _ => c) fx0 fy0 fz1) / 6 = c
      rw [condorcetExp3_const c fx1 fy1 fz0, condorcetExp3_const c fx1 fy0 fz0,
          condorcetExp3_const c fx0 fy1 fz0, condorcetExp3_const c fx0 fy1 fz1,
          condorcetExp3_const c fx1 fy0 fz1, condorcetExp3_const c fx0 fy0 fz1]
      have h6 : c + c + c + c + c + c = 6 * c := by
        have h61 : (1 : Q) + 1 + 1 + 1 + 1 + 1 = 6 := by rat_decide
        rw [← h61, Q.add_mul, Q.add_mul, Q.add_mul, Q.add_mul, Q.add_mul, Q.one_mul]
      rw [h6, Q.mul_comm, Q.mul_div_cancel (by rat_decide)]

private theorem condorcetExp3_add (Φ Ψ : Q → Q → Q → Q) :
    {n : Nat} → (fx fy fz : DyadicTree n) →
    condorcetExp3 (fun a b c => Φ a b c + Ψ a b c) fx fy fz =
      condorcetExp3 Φ fx fy fz + condorcetExp3 Ψ fx fy fz
  | 0, .leaf _, .leaf _, .leaf _ => rfl
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 => by
      simp only [condorcetExp3]
      rw [condorcetExp3_add Φ Ψ fx1 fy1 fz0, condorcetExp3_add Φ Ψ fx1 fy0 fz0,
          condorcetExp3_add Φ Ψ fx0 fy1 fz0, condorcetExp3_add Φ Ψ fx0 fy1 fz1,
          condorcetExp3_add Φ Ψ fx1 fy0 fz1, condorcetExp3_add Φ Ψ fx0 fy0 fz1,
          ← rat_add_div]
      congr 1
      ac_rfl

private theorem condorcetExp3_smul (k : Q) (Φ : Q → Q → Q → Q) :
    {n : Nat} → (fx fy fz : DyadicTree n) →
    condorcetExp3 (fun a b c => k * Φ a b c) fx fy fz = k * condorcetExp3 Φ fx fy fz
  | 0, .leaf _, .leaf _, .leaf _ => rfl
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 => by
      simp only [condorcetExp3]
      rw [condorcetExp3_smul k Φ fx1 fy1 fz0, condorcetExp3_smul k Φ fx1 fy0 fz0,
          condorcetExp3_smul k Φ fx0 fy1 fz0, condorcetExp3_smul k Φ fx0 fy1 fz1,
          condorcetExp3_smul k Φ fx1 fy0 fz1, condorcetExp3_smul k Φ fx0 fy0 fz1]
      rw [← Q.mul_add, ← Q.mul_add, ← Q.mul_add, ← Q.mul_add, ← Q.mul_add,
          Q.div_def, Q.div_def, Q.mul_assoc]

private theorem E_mul_noiseOp_neg_third_branch {n : Nat} (f1 f0 g1 g0 : DyadicTree n) :
    E (mul (.branch f1 f0) (noiseOp (-1 / 3) (.branch g1 g0))) =
      (E (mul f1 (noiseOp (-1 / 3) g1)) +
       2 * E (mul f1 (noiseOp (-1 / 3) g0)) +
       2 * E (mul f0 (noiseOp (-1 / 3) g1)) +
       E (mul f0 (noiseOp (-1 / 3) g0))) / 6 := by
  let G1 := noiseOp (-1 / 3) g1
  let G0 := noiseOp (-1 / 3) g0
  have hG_add : noiseOp (-1 / 3) (half (add g1 g0)) = half (add G1 G0) := by
    rw [half, noiseOp_smul, noiseOp_add]; rfl
  have hG_sub : noiseOp (-1 / 3) (half (sub g1 g0)) = half (sub G1 G0) := by
    have hsub_eq : sub g1 g0 = add g1 (smul (-1) g0) := by
      apply ext_evalPt; intro x
      have hsm : ∀ {m : Nat} (c : Q) (t : DyadicTree m) (p : CubePt m),
          evalPt (smul c t) p = c * evalPt t p := by
        intro m c t p; induction m with
        | zero => cases t; cases p; rfl
        | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [smul, evalPt] <;> exact ih _ _
      rw [evalPt_sub, evalPt_add, hsm, Q.neg_mul, Q.one_mul, ← Q.sub_eq_add_neg]
    have hsub_G : sub G1 G0 = add G1 (smul (-1) G0) := by
      apply ext_evalPt; intro x
      have hsm : ∀ {m : Nat} (c : Q) (t : DyadicTree m) (p : CubePt m),
          evalPt (smul c t) p = c * evalPt t p := by
        intro m c t p; induction m with
        | zero => cases t; cases p; rfl
        | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [smul, evalPt] <;> exact ih _ _
      rw [evalPt_sub, evalPt_add, hsm, Q.neg_mul, Q.one_mul, ← Q.sub_eq_add_neg]
    rw [half, hsub_eq, noiseOp_smul, noiseOp_add, noiseOp_smul, ← hsub_G]; rfl
  have hhi : add (half (add G1 G0)) (smul (-1 / 3) (half (sub G1 G0))) =
      add (smul (1 / 3) G1) (smul (2 / 3) G0) := by
    apply ext_evalPt; intro x
    have hsm : ∀ {m : Nat} (c : Q) (t : DyadicTree m) (p : CubePt m),
        evalPt (smul c t) p = c * evalPt t p := by
      intro m c t p; induction m with
      | zero => cases t; cases p; rfl
      | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [smul, evalPt] <;> exact ih _ _
    simp only [half, evalPt_add, evalPt_sub, hsm]
    let a := evalPt G1 x; let b := evalPt G0 x
    change (1 / 2 : Q) * (a + b) + (-1 / 3 : Q) * ((1 / 2 : Q) * (a - b)) =
           (1 / 3 : Q) * a + (2 / 3 : Q) * b
    rw [Q.mul_add, rat_mul_sub, rat_mul_sub, ← Q.mul_assoc, ← Q.mul_assoc]
    have c1 : (-1 / 3 : Q) * (1 / 2 : Q) = (-1 / 6 : Q) := by rat_decide
    have c2 : (1 / 2 : Q) + (-1 / 6 : Q) = (1 / 3 : Q) := by rat_decide
    have c3 : (1 / 2 : Q) + -((-1 / 6 : Q)) = (2 / 3 : Q) := by rat_decide
    rw [c1, Q.sub_eq_add_neg ((-1 / 6 : Q) * a), ← Q.neg_mul]
    have hrearr : (1 / 2 : Q) * a + (1 / 2 : Q) * b + ((-1 / 6 : Q) * a + -(-1 / 6 : Q) * b) =
        ((1 / 2 : Q) * a + (-1 / 6 : Q) * a) + ((1 / 2 : Q) * b + -(-1 / 6 : Q) * b) := by ac_rfl
    rw [hrearr, ← Q.add_mul, ← Q.add_mul, c2, c3]
  have hlo : sub (half (add G1 G0)) (smul (-1 / 3) (half (sub G1 G0))) =
      add (smul (2 / 3) G1) (smul (1 / 3) G0) := by
    apply ext_evalPt; intro x
    have hsm : ∀ {m : Nat} (c : Q) (t : DyadicTree m) (p : CubePt m),
        evalPt (smul c t) p = c * evalPt t p := by
      intro m c t p; induction m with
      | zero => cases t; cases p; rfl
      | succ m ih => cases t; cases p with | cons b r => cases b <;> simp [smul, evalPt] <;> exact ih _ _
    simp only [half, evalPt_add, evalPt_sub, hsm]
    let a := evalPt G1 x; let b := evalPt G0 x
    change (1 / 2 : Q) * (a + b) - (-1 / 3 : Q) * ((1 / 2 : Q) * (a - b)) =
           (2 / 3 : Q) * a + (1 / 3 : Q) * b
    rw [Q.mul_add, rat_mul_sub, rat_mul_sub, ← Q.mul_assoc, ← Q.mul_assoc]
    have c1 : (-1 / 3 : Q) * (1 / 2 : Q) = (-1 / 6 : Q) := by rat_decide
    have c2 : (1 / 2 : Q) + -((-1 / 6 : Q)) = (2 / 3 : Q) := by rat_decide
    have c3 : (1 / 2 : Q) + (-1 / 6 : Q) = (1 / 3 : Q) := by rat_decide
    rw [c1, Q.sub_eq_add_neg ((1 / 2 : Q) * a + (1 / 2 : Q) * b),
        Q.sub_eq_add_neg ((-1 / 6 : Q) * a), Q.neg_add, Q.neg_neg, ← Q.neg_mul]
    have hrearr : (1 / 2 : Q) * a + (1 / 2 : Q) * b + (-(-1 / 6 : Q) * a + (-1 / 6 : Q) * b) =
        ((1 / 2 : Q) * a + -(-1 / 6 : Q) * a) + ((1 / 2 : Q) * b + (-1 / 6 : Q) * b) := by ac_rfl
    rw [hrearr, ← Q.add_mul, ← Q.add_mul, c2, c3]
  change (E (mul f1 (add (noiseOp (-1 / 3) (half (add g1 g0)))
                         (smul (-1 / 3) (noiseOp (-1 / 3) (half (sub g1 g0)))))) +
          E (mul f0 (sub (noiseOp (-1 / 3) (half (add g1 g0)))
                         (smul (-1 / 3) (noiseOp (-1 / 3) (half (sub g1 g0))))))) / 2 = _
  rw [hG_add, hG_sub, hhi, hlo, mul_add, mul_add, smul_mul_right, smul_mul_right,
      smul_mul_right, smul_mul_right, E_add, E_add, E_smul, E_smul, E_smul, E_smul]
  let A := E (mul f1 G1); let B := E (mul f1 G0)
  let C := E (mul f0 G1); let D := E (mul f0 G0)
  change ((1 / 3 : Q) * A + (2 / 3 : Q) * B + ((2 / 3 : Q) * C + (1 / 3 : Q) * D)) / 2
      = (A + 2 * B + 2 * C + D) / 6
  rw [Q.div_def _ 2, Q.div_def _ 6]
  have k1 : (1 / 3 : Q) * (2 : Q)⁻¹ = (6 : Q)⁻¹ := by rat_decide
  have k2 : (2 / 3 : Q) * (2 : Q)⁻¹ = 2 * (6 : Q)⁻¹ := by rat_decide
  rw [Q.add_mul _ _ (2 : Q)⁻¹, Q.add_mul _ _ (2 : Q)⁻¹, Q.add_mul _ _ (2 : Q)⁻¹]
  have r1 : (1 / 3 : Q) * A * (2 : Q)⁻¹ = A * ((1 / 3 : Q) * (2 : Q)⁻¹) := by ac_rfl
  have r2 : (2 / 3 : Q) * B * (2 : Q)⁻¹ = B * ((2 / 3 : Q) * (2 : Q)⁻¹) := by ac_rfl
  have r3 : (2 / 3 : Q) * C * (2 : Q)⁻¹ = C * ((2 / 3 : Q) * (2 : Q)⁻¹) := by ac_rfl
  have r4 : (1 / 3 : Q) * D * (2 : Q)⁻¹ = D * ((1 / 3 : Q) * (2 : Q)⁻¹) := by ac_rfl
  rw [r1, r2, r3, r4, k1, k2]
  have s2 : B * (2 * (6 : Q)⁻¹) = (2 * B) * (6 : Q)⁻¹ := by ac_rfl
  have s3 : C * (2 * (6 : Q)⁻¹) = (2 * C) * (6 : Q)⁻¹ := by ac_rfl
  rw [s2, s3, ← Q.add_mul, ← Q.add_mul, ← Q.add_mul]
  congr 1; ac_rfl

private theorem condorcetExp3_ab : {n : Nat} → (fx fy fz : DyadicTree n) →
    condorcetExp3 (fun a b _ => a * b) fx fy fz = E (mul fx (noiseOp (-1 / 3) fy))
  | 0, .leaf _, .leaf _, .leaf _ => rfl
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 => by
      simp only [condorcetExp3]
      rw [condorcetExp3_ab fx1 fy1 fz0, condorcetExp3_ab fx1 fy0 fz0,
          condorcetExp3_ab fx0 fy1 fz0, condorcetExp3_ab fx0 fy1 fz1,
          condorcetExp3_ab fx1 fy0 fz1, condorcetExp3_ab fx0 fy0 fz1,
          E_mul_noiseOp_neg_third_branch]
      congr 1
      have h2x : ∀ x : Q, x + x = 2 * x := by
        intro x
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [← h11, Q.add_mul, Q.one_mul]
      rw [← h2x (E (mul fx1 (noiseOp (-1 / 3) fy0))), ← h2x (E (mul fx0 (noiseOp (-1 / 3) fy1)))]
      ac_rfl

private theorem condorcetExp3_bc : {n : Nat} → (fx fy fz : DyadicTree n) →
    condorcetExp3 (fun _ b c => b * c) fx fy fz = E (mul fy (noiseOp (-1 / 3) fz))
  | 0, .leaf _, .leaf _, .leaf _ => rfl
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 => by
      simp only [condorcetExp3]
      rw [condorcetExp3_bc fx1 fy1 fz0, condorcetExp3_bc fx1 fy0 fz0,
          condorcetExp3_bc fx0 fy1 fz0, condorcetExp3_bc fx0 fy1 fz1,
          condorcetExp3_bc fx1 fy0 fz1, condorcetExp3_bc fx0 fy0 fz1,
          E_mul_noiseOp_neg_third_branch]
      congr 1
      have h2x : ∀ x : Q, x + x = 2 * x := by
        intro x
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [← h11, Q.add_mul, Q.one_mul]
      rw [← h2x (E (mul fy1 (noiseOp (-1 / 3) fz0))), ← h2x (E (mul fy0 (noiseOp (-1 / 3) fz1)))]
      ac_rfl

private theorem condorcetExp3_ca : {n : Nat} → (fx fy fz : DyadicTree n) →
    condorcetExp3 (fun a _ c => c * a) fx fy fz = E (mul fz (noiseOp (-1 / 3) fx))
  | 0, .leaf _, .leaf _, .leaf _ => rfl
  | _ + 1, .branch fx1 fx0, .branch fy1 fy0, .branch fz1 fz0 => by
      simp only [condorcetExp3]
      rw [condorcetExp3_ca fx1 fy1 fz0, condorcetExp3_ca fx1 fy0 fz0,
          condorcetExp3_ca fx0 fy1 fz0, condorcetExp3_ca fx0 fy1 fz1,
          condorcetExp3_ca fx1 fy0 fz1, condorcetExp3_ca fx0 fy0 fz1,
          E_mul_noiseOp_neg_third_branch]
      congr 1
      have h2x : ∀ x : Q, x + x = 2 * x := by
        intro x
        have h11 : (1 : Q) + 1 = 2 := by rat_decide
        rw [← h11, Q.add_mul, Q.one_mul]
      rw [← h2x (E (mul fz1 (noiseOp (-1 / 3) fx0))), ← h2x (E (mul fz0 (noiseOp (-1 / 3) fx1)))]
      ac_rfl

/-- **Theorem 4b (General 3-Rule Kalai Fourier Formula for all `n : Nat`)**:
    For any three pairwise rules `f, g, h` on `n` voters,
    `E_{6^n}[NAE_3(f(x), g(y), h(z))] = 3/4 - (1/4) (E[f T_{-1/3} g] + E[g T_{-1/3} h] + E[h T_{-1/3} f])`. -/
theorem kalai_three_rule_formula_all_n {n : Nat} (f g h : DyadicTree n) :
    condorcetExp3 nae3 f g h =
      3 / 4 - (1 / 4) * (E (mul f (noiseOp (-1 / 3) g)) +
                         E (mul g (noiseOp (-1 / 3) h)) +
                         E (mul h (noiseOp (-1 / 3) f))) := by
  have hnae_eq : nae3 = fun a b c =>
      (3 / 4 : Q) + (-1 / 4 : Q) * ((a * b + b * c) + c * a) := by
    funext a b c
    simp only [nae3]
    rw [Q.div_def, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_mul, Q.add_mul, Q.add_mul, Q.neg_mul, Q.neg_mul, Q.neg_mul]
    have h34 : (3 : Q) * (4 : Q)⁻¹ = (3 / 4 : Q) := by rat_decide
    have hm14 : (-1 / 4 : Q) = -((4 : Q)⁻¹) := by rat_decide
    rw [h34, hm14, Q.mul_add, Q.mul_add, Q.neg_mul, Q.neg_mul, Q.neg_mul,
        Q.mul_comm ((4 : Q)⁻¹) (a * b), Q.mul_comm ((4 : Q)⁻¹) (b * c),
        Q.mul_comm ((4 : Q)⁻¹) (c * a)]
    ac_rfl
  rw [hnae_eq, condorcetExp3_add, condorcetExp3_const, condorcetExp3_smul,
      condorcetExp3_add, condorcetExp3_add, condorcetExp3_ab, condorcetExp3_bc, condorcetExp3_ca]
  have hm : (-1 / 4 : Q) = -(1 / 4 : Q) := by rat_decide
  rw [hm, Q.neg_mul, ← Q.sub_eq_add_neg]

/-- **Theorem 4c (Kalai's Exact Arrow Formula for all `n : Nat`)**:
    `condorcetProbRational f = 3/4 - (3/4) · Stab_{-1/3}(f) = 3/4 - (3/4) ∑_S (-1/3)^{|S|} f̂(S)^2`. -/
theorem kalai_arrow_formula_all_n {n : Nat} (f : DyadicTree n) :
    condorcetProbRational f = 3 / 4 - (3 / 4) * stab (-1 / 3) f := by
  rw [condorcetProbRational, kalai_three_rule_formula_all_n]
  change 3 / 4 - (1 / 4) * (stab (-1 / 3) f + stab (-1 / 3) f + stab (-1 / 3) f) = _
  have h3x : ∀ x : Q, x + x + x = 3 * x := by
    intro x; have h111 : (1 : Q) + 1 + 1 = 3 := by rat_decide
    rw [← h111, Q.add_mul, Q.add_mul, Q.one_mul]
  rw [h3x, ← Q.mul_assoc]
  have h143 : (1 / 4 : Q) * 3 = 3 / 4 := by rat_decide
  rw [h143]

theorem kalai_arrow_fourier_formula_all_n {n : Nat} (f : DyadicTree n) :
    condorcetProbRational f = 3 / 4 - (3 / 4) * rhoWeightedSum (-1 / 3) (sq (fourier f)) := by
  rw [kalai_arrow_formula_all_n, stab_eq_fourier_sum]

/-! ## Quantitative Condorcet Gap (`2 / 9`, Sharp!) and Arrow's Impossibility Theorem -/

private theorem pow_neg_third_bounds (d : Nat) (hd : 2 ≤ d) :
    (-1 / 27 : Q) ≤ (-1 / 3 : Q) ^ d ∧ (-1 / 3 : Q) ^ d ≤ (1 / 9 : Q) := by
  have hboth : ∀ t : Nat, (-1 / 27 : Q) ≤ (-1 / 3 : Q) ^ (t + 2) ∧
      (-1 / 3 : Q) ^ (t + 2) ≤ (1 / 9 : Q) := by
    intro t
    induction t with
    | zero => constructor <;> rat_decide
    | succ t' ih =>
      obtain ⟨hlo, hhi⟩ := ih
      rw [Q.pow_succ]
      have hpos : (0 : Q) ≤ 1 / 3 := by rat_decide
      have hrew : ∀ x : Q, x * (-1 / 3 : Q) = -(x * (1 / 3 : Q)) := by
        intro x; have h13 : (-1 / 3 : Q) = -(1 / 3 : Q) := by rat_decide
        rw [h13, Q.mul_neg]
      constructor
      · rw [hrew]
        have h1 := rat_mul_le_mul_of_nonneg_right hhi hpos
        have h2 := Q.neg_le_neg h1
        have h3 : (-1 / 27 : Q) = -((1 / 9 : Q) * (1 / 3 : Q)) := by rat_decide
        rwa [← h3] at h2
      · rw [hrew]
        have h1 := rat_mul_le_mul_of_nonneg_right hlo hpos
        have h2 := Q.neg_le_neg h1
        have h3 : -((-1 / 27 : Q) * (1 / 3 : Q)) ≤ (1 / 9 : Q) := by rat_decide
        exact Q.le_trans h2 h3
  have hdeq : d = (d - 2) + 2 := by omega
  rw [hdeq]
  exact hboth (d - 2)

private theorem rhoWeightedSum_neg_third_ge_shifted (d : Nat) (hd : 2 ≤ d) :
    {n : Nat} → {c : DyadicTree n} → AllNonneg c →
    (-1 / 27 : Q) * sumTree c ≤ (-1 / 3 : Q) ^ d * rhoWeightedSum (-1 / 3) c
  | 0, .leaf v, hv =>
      rat_mul_le_mul_of_nonneg_right (pow_neg_third_bounds d hd).1 hv
  | _ + 1, .branch a b, hab => by
      simp only [sumTree, rhoWeightedSum, Q.mul_add]
      have hA := rhoWeightedSum_neg_third_ge_shifted d hd hab.1
      have hB := rhoWeightedSum_neg_third_ge_shifted (d + 1) (by omega) hab.2
      rw [Q.pow_succ, Q.mul_assoc] at hB
      exact rat_add_le_add hA hB

private theorem neg_third_posDeg_bound : {n : Nat} → {c : DyadicTree n} → AllNonneg c →
    (-1 / 27 : Q) * (sumTree c - leafZero c) ≤
      (-1 / 3 : Q) * (rhoWeightedSum (-1 / 3) c - leafZero c)
  | 0, .leaf v, _ => by
      simp [sumTree, leafZero, rhoWeightedSum, Q.sub_self, Q.mul_zero]
      exact Q.le_refl
  | _ + 1, .branch a b, hab => by
      simp only [sumTree, leafZero, rhoWeightedSum]
      have hsub1 : sumTree a + sumTree b - leafZero a = (sumTree a - leafZero a) + sumTree b := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; ac_rfl
      have hsub2 : rhoWeightedSum (-1 / 3) a + (-1 / 3 : Q) * rhoWeightedSum (-1 / 3) b - leafZero a =
          (rhoWeightedSum (-1 / 3) a - leafZero a) + (-1 / 3 : Q) * rhoWeightedSum (-1 / 3) b := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]; ac_rfl
      rw [hsub1, hsub2, Q.mul_add, Q.mul_add]
      have hA := neg_third_posDeg_bound hab.1
      have hB := rhoWeightedSum_neg_third_ge_shifted 2 (by omega) hab.2
      have hpow2 : (-1 / 3 : Q) ^ 2 = (-1 / 3 : Q) * (-1 / 3 : Q) := by rat_decide
      rw [hpow2, Q.mul_assoc] at hB
      exact rat_add_le_add hA hB

private theorem rhoWeightedSum_neg_third_ge_decomp : {n : Nat} → {c : DyadicTree n} → AllNonneg c →
    (-1 / 27 : Q) * (sumTree c - leafZero c - levelSum 1 c) ≤
      rhoWeightedSum (-1 / 3) c - leafZero c + (1 / 3 : Q) * levelSum 1 c
  | 0, .leaf v, _ => by
      simp [sumTree, leafZero, levelSum, rhoWeightedSum, Q.sub_self,
            Q.mul_zero, Q.add_zero]
      exact Q.le_refl
  | _ + 1, .branch a b, hab => by
      simp only [sumTree, leafZero, levelSum, levelSum_zero_eq_leafZero, rhoWeightedSum]
      have hL : sumTree a + sumTree b - leafZero a - (levelSum 1 a + leafZero b) =
          (sumTree a - leafZero a - levelSum 1 a) + (sumTree b - leafZero b) := by
        rw [Q.sub_eq_add_neg (sumTree a + sumTree b), Q.sub_eq_add_neg,
            Q.sub_eq_add_neg (sumTree a), Q.sub_eq_add_neg, Q.sub_eq_add_neg (sumTree b),
            Q.neg_add]
        ac_rfl
      have hR : rhoWeightedSum (-1 / 3) a + (-1 / 3 : Q) * rhoWeightedSum (-1 / 3) b - leafZero a +
          (1 / 3 : Q) * (levelSum 1 a + leafZero b) =
          (rhoWeightedSum (-1 / 3) a - leafZero a + (1 / 3 : Q) * levelSum 1 a) +
          (-1 / 3 : Q) * (rhoWeightedSum (-1 / 3) b - leafZero b) := by
        rw [Q.mul_add, rat_mul_sub]
        have hm : (-1 / 3 : Q) * leafZero b = -((1 / 3 : Q) * leafZero b) := by
          have c1 : (-1 / 3 : Q) = -(1 / 3 : Q) := by rat_decide
          rw [c1, Q.neg_mul]
        rw [hm, Q.sub_eq_add_neg ((-1 / 3 : Q) * rhoWeightedSum (-1 / 3) b), Q.neg_neg,
            Q.sub_eq_add_neg (rhoWeightedSum (-1 / 3) a + (-1 / 3 : Q) * rhoWeightedSum (-1 / 3) b),
            Q.sub_eq_add_neg (rhoWeightedSum (-1 / 3) a)]
        ac_rfl
      rw [hL, hR, Q.mul_add]
      exact rat_add_le_add (rhoWeightedSum_neg_third_ge_decomp hab.1) (neg_third_posDeg_bound hab.2)

/-- **Theorem 4d (Strong Quantitative Condorcet Gap for all `n : Nat`)**:
    For every Boolean voting rule `f : {-1, +1}^n → {-1, +1}` (balanced or not),
    `1 - NAE_3(f) ≥ W_0(f) + (2 / 9) * (1 - W_0(f) - W_1(f))`. -/
theorem kalai_quantitative_condorcet_gap_strong {n : Nat} {f : DyadicTree n} (hf : IsBoolean f) :
    fourierWeight f 0 + (2 / 9 : Q) * (1 - fourierWeight f 0 - fourierWeight f 1) ≤
      1 - condorcetProbRational f := by
  let c := sq (fourier f)
  have hsum1 : sumTree c = 1 := hf.sum_fourier_sq_eq_one
  have hw0 : fourierWeight f 0 = leafZero c := levelSum_zero_eq_leafZero c
  have hdecomp := rhoWeightedSum_neg_third_ge_decomp (sq_allNonneg (fourier f))
  change (-1 / 27 : Q) * (sumTree c - leafZero c - levelSum 1 c) ≤
      rhoWeightedSum (-1 / 3) c - leafZero c + (1 / 3 : Q) * levelSum 1 c at hdecomp
  rw [hsum1, ← hw0] at hdecomp
  change (-1 / 27 : Q) * (1 - fourierWeight f 0 - fourierWeight f 1) ≤
      rhoWeightedSum (-1 / 3) c - fourierWeight f 0 + (1 / 3 : Q) * fourierWeight f 1 at hdecomp
  have h1m : 1 - condorcetProbRational f = (1 / 4 : Q) + (3 / 4 : Q) * rhoWeightedSum (-1 / 3) c := by
    rw [kalai_arrow_fourier_formula_all_n]
    have hsub : (1 : Q) - (3 / 4 : Q) = (1 / 4 : Q) := by rat_decide
    rw [Q.sub_eq_add_neg 1, Q.sub_eq_add_neg (3 / 4 : Q), Q.neg_add, Q.neg_neg,
        ← Q.add_assoc, ← Q.sub_eq_add_neg 1, hsub]
  rw [h1m]
  have hmul := rat_mul_le_mul_of_nonneg_left hdecomp (show (0 : Q) ≤ 3 / 4 by rat_decide)
  let W0 := fourierWeight f 0
  let W1 := fourierWeight f 1
  let R := rhoWeightedSum (-1 / 3) c
  have hL_id : (3 / 4 : Q) * ((-1 / 27 : Q) * (1 - W0 - W1)) +
      ((1 / 4 : Q) + (3 / 4 : Q) * W0 - (1 / 4 : Q) * W1) =
      W0 + (2 / 9 : Q) * (1 - W0 - W1) := by
    rw [← Q.mul_assoc]
    have c1 : (3 / 4 : Q) * (-1 / 27 : Q) = (-1 / 36 : Q) := by rat_decide
    rw [c1]
    have c2 : (1 / 4 : Q) + (3 / 4 : Q) * W0 - (1 / 4 : Q) * W1 =
        W0 + (1 / 4 : Q) * (1 - W0 - W1) := by
      rw [rat_mul_sub, rat_mul_sub, Q.mul_one]
      have k : (1 : Q) - (1 / 4 : Q) = (3 / 4 : Q) := by rat_decide
      have hw : W0 + -((1 / 4 : Q) * W0) = (3 / 4 : Q) * W0 := by
        rw [← Q.sub_eq_add_neg]
        have h1 : W0 - (1 / 4 : Q) * W0 = 1 * W0 - (1 / 4 : Q) * W0 := by rw [Q.one_mul]
        rw [h1, ← rat_sub_mul, k]
      rw [Q.sub_eq_add_neg (1 / 4 : Q), Q.sub_eq_add_neg ((1 / 4 : Q) + -((1 / 4 : Q) * W0)),
          Q.sub_eq_add_neg ((1 / 4 : Q) + (3 / 4 : Q) * W0)]
      have hrw : W0 + ((1 / 4 : Q) + -((1 / 4 : Q) * W0) + -((1 / 4 : Q) * W1)) =
          (1 / 4 : Q) + (W0 + -((1 / 4 : Q) * W0)) + -((1 / 4 : Q) * W1) := by ac_rfl
      rw [hrw, hw]
    rw [c2, Q.add_comm ((-1 / 36 : Q) * (1 - W0 - W1)),
        Q.add_assoc W0, ← Q.add_mul]
    have c3 : (1 / 4 : Q) + (-1 / 36 : Q) = (2 / 9 : Q) := by rat_decide
    rw [c3]
  have hR_id : (3 / 4 : Q) * (R - W0 + (1 / 3 : Q) * W1) +
      ((1 / 4 : Q) + (3 / 4 : Q) * W0 - (1 / 4 : Q) * W1) =
      (1 / 4 : Q) + (3 / 4 : Q) * R := by
    rw [Q.mul_add, rat_mul_sub, ← Q.mul_assoc]
    have c1 : (3 / 4 : Q) * (1 / 3 : Q) = (1 / 4 : Q) := by rat_decide
    rw [c1]
    let a := (3 / 4 : Q) * R
    let b := (3 / 4 : Q) * W0
    let d := (1 / 4 : Q) * W1
    let q := (1 / 4 : Q)
    change (a - b + d) + (q + b - d) = q + a
    rw [Q.sub_eq_add_neg a b, Q.sub_eq_add_neg (q + b) d]
    have hrw : a + -b + d + (q + b + -d) = (q + a) + ((-b + b) + (d + -d)) := by ac_rfl
    rw [hrw, Q.neg_add_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
  have hfinal := (Q.add_le_add_right (c := (1 / 4 : Q) + (3 / 4 : Q) * W0 - (1 / 4 : Q) * W1)).mpr hmul
  rwa [hL_id, hR_id] at hfinal

/-- **Theorem 4e (Kalai's Sharp Quantitative Condorcet Gap for all `n : Nat`)**:
    For every Boolean voting rule `f : {-1, +1}^n → {-1, +1}`,
    `1 - NAE_3(f) ≥ (2 / 9) * (1 - W_1(f))`.
    The constant `2 / 9` is exact and sharp (attained by 3-voter Majority and 3-voter Parity). -/
theorem kalai_quantitative_condorcet_gap {n : Nat} {f : DyadicTree n} (hf : IsBoolean f) :
    (2 / 9 : Q) * (1 - fourierWeight f 1) ≤ 1 - condorcetProbRational f := by
  have hstrong := kalai_quantitative_condorcet_gap_strong hf
  have hw0_nn : 0 ≤ fourierWeight f 0 := by
    rw [fourierWeight_zero]
    exact rat_sq_nonneg (E f)
  have hstep : (2 / 9 : Q) * (1 - fourierWeight f 1) ≤
      fourierWeight f 0 + (2 / 9 : Q) * (1 - fourierWeight f 0 - fourierWeight f 1) := by
    have hdiff : fourierWeight f 0 + (2 / 9 : Q) * (1 - fourierWeight f 0 - fourierWeight f 1) -
        (2 / 9 : Q) * (1 - fourierWeight f 1) = (7 / 9 : Q) * fourierWeight f 0 := by
      let W0 := fourierWeight f 0
      let W1 := fourierWeight f 1
      change W0 + (2 / 9 : Q) * (1 - W0 - W1) - (2 / 9 : Q) * (1 - W1) = (7 / 9 : Q) * W0
      have h1 : (1 - W0 - W1) = (1 - W1) - W0 := by
        rw [Q.sub_eq_add_neg 1 W0, Q.sub_eq_add_neg, Q.sub_eq_add_neg 1 W1,
            Q.sub_eq_add_neg]; ac_rfl
      rw [h1, rat_mul_sub]
      rw [Q.sub_eq_add_neg ((2 / 9 : Q) * (1 - W1)),
          Q.sub_eq_add_neg (W0 + ((2 / 9 : Q) * (1 - W1) + -((2 / 9 : Q) * W0)))]
      have hrw : W0 + ((2 / 9 : Q) * (1 - W1) + -((2 / 9 : Q) * W0)) + -((2 / 9 : Q) * (1 - W1)) =
          (W0 + -((2 / 9 : Q) * W0)) + ((2 / 9 : Q) * (1 - W1) + -((2 / 9 : Q) * (1 - W1))) := by ac_rfl
      rw [hrw, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
      have h1w : W0 - (2 / 9 : Q) * W0 = 1 * W0 - (2 / 9 : Q) * W0 := by rw [Q.one_mul]
      rw [h1w, ← rat_sub_mul]
      have h79 : (1 : Q) - (2 / 9 : Q) = (7 / 9 : Q) := by rat_decide
      rw [h79]
    have hnn : 0 ≤ (7 / 9 : Q) * fourierWeight f 0 := Q.mul_nonneg (by rat_decide) hw0_nn
    rw [← hdiff] at hnn
    have h := (Q.add_le_add_right (c := (2 / 9 : Q) * (1 - fourierWeight f 1))).mpr hnn
    rwa [Q.zero_add, Q.sub_add_cancel] at h
  exact Q.le_trans hstep hstrong

/-- **Theorem 4f (Kalai's Exact Arrow's Impossibility Theorem for all `n : Nat`)**:
    Any Boolean pairwise voting rule `f : {-1, +1}^n → {-1, +1}` with zero probability
    of Condorcet cycles (`condorcetProbRational f = 1`) must be a dictatorship or
    anti-dictatorship (`f = ±x_i`). -/
theorem kalai_arrow_impossibility_all_n {n : Nat} {f : DyadicTree n}
    (hf : IsBoolean f) (harrow : condorcetProbRational f = 1) :
    IsDictatorOrAnti f := by
  have hgap := kalai_quantitative_condorcet_gap hf
  rw [harrow, Q.sub_self] at hgap
  have hw1_le : fourierWeight f 1 ≤ 1 := by
    have hsum := hf.sum_fourier_sq_eq_one
    rw [sumTree_eq_levelSum1_add_nonDeg1Sum] at hsum
    change fourierWeight f 1 + nonDeg1Sum (sq (fourier f)) = 1 at hsum
    have hnd : 0 ≤ nonDeg1Sum (sq (fourier f)) := nonDeg1Sum_nonneg (sq_allNonneg _)
    have h := (Q.add_le_add_left (c := fourierWeight f 1)).mpr hnd
    rwa [Q.add_zero, hsum] at h
  have h1m_le : 1 - fourierWeight f 1 ≤ 0 := by
    have hpos : (0 : Q) < 2 / 9 := by rat_decide
    have hdiv := rat_div_le_div_of_pos hgap hpos
    rw [Q.mul_comm, Q.mul_div_cancel (Q.ne_of_gt hpos), rat_zero_div] at hdiv
    exact hdiv
  have h1m_ge : 0 ≤ 1 - fourierWeight f 1 := by
    have h := (Q.add_le_add_right (c := -fourierWeight f 1)).mpr hw1_le
    rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at h
  have h1m_eq : 1 - fourierWeight f 1 = 0 := Q.le_antisymm h1m_le h1m_ge
  have hw1_eq : fourierWeight f 1 = 1 := by
    have h := congrArg (fun x => x + fourierWeight f 1) h1m_eq
    rw [Q.sub_add_cancel, Q.zero_add] at h
    exact h.symm
  exact (dictator_iff_weight1_eq_one hf).mp hw1_eq

/-- **Theorem 4g (Unanimous Arrow's Impossibility Theorem for all `n : Nat`)**:
    Any unanimous (`f(+1, ..., +1) = +1`), Condorcet-cycle-free Boolean voting rule
    is necessarily a positive dictatorship `f = +x_i`. -/
theorem kalai_arrow_unanimous_dictator_all_n {n : Nat} {f : DyadicTree n}
    (hf : IsBoolean f) (hunam : evalPt f (CubePt.allTrue n) = 1)
    (harrow : condorcetProbRational f = 1) :
    ∃ i : Fin n, f = dictator i true := by
  obtain ⟨i, s, rfl⟩ := kalai_arrow_impossibility_all_n hf harrow
  cases s with
  | true => exact ⟨i, rfl⟩
  | false =>
    rw [evalPt_dictator_allTrue] at hunam
    exact False.elim ((by rat_decide : (-1 : Q) ≠ 1) hunam)

/-! ## Formal Sharpness Witnesses: 3-Voter Majority (`Maj_3`) and 3-Voter Parity (`χ_3`) -/

/-- 3-voter Majority function `Maj_3(x_1, x_2, x_3) ∈ {-1, +1}`. -/
def maj3 : DyadicTree 3 :=
  .branch
    (.branch (.branch (.leaf 1) (.leaf 1)) (.branch (.leaf 1) (.leaf (-1))))
    (.branch (.branch (.leaf 1) (.leaf (-1))) (.branch (.leaf (-1)) (.leaf (-1))))

/-- 3-voter Parity function `χ_{1,2,3}(x_1, x_2, x_3) = x_1 x_2 x_3 ∈ {-1, +1}`. -/
def parity3 : DyadicTree 3 :=
  chi (.cons true (.cons true (.cons true .nil)))

theorem maj3_isBoolean : IsBoolean maj3 := by
  unfold maj3
  refine ⟨⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inr rfl⟩⟩,
          ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩⟩⟩

private theorem fourier_maj3_eq :
    fourier maj3 =
      .branch
        (.branch (.branch (.leaf 0) (.leaf (1 / 2))) (.branch (.leaf (1 / 2)) (.leaf 0)))
        (.branch (.branch (.leaf (1 / 2)) (.leaf 0)) (.branch (.leaf 0) (.leaf (-1 / 2)))) := by
  apply ext_evalSub
  intro S
  cases S with
  | cons b1 S1 =>
    cases S1 with
    | cons b2 S2 =>
      cases S2 with
      | cons b3 S3 =>
        cases S3
        cases b1 <;> cases b2 <;> cases b3 <;>
          (simp only [maj3, fourier, half, smul, add, sub, evalSub,
                      Bool.false_eq_true, ↓reduceIte]; rat_decide)

private theorem fourier_parity3_eq :
    fourier parity3 =
      .branch
        (.branch (.branch (.leaf 0) (.leaf 0)) (.branch (.leaf 0) (.leaf 0)))
        (.branch (.branch (.leaf 0) (.leaf 0)) (.branch (.leaf 0) (.leaf 1))) := by
  apply ext_evalSub
  intro S
  cases S with
  | cons b1 S1 =>
    cases S1 with
    | cons b2 S2 =>
      cases S2 with
      | cons b3 S3 =>
        cases S3
        cases b1 <;> cases b2 <;> cases b3 <;>
          (simp only [parity3, chi, neg, fourier, half, smul, add, sub, evalSub,
                      Bool.false_eq_true, ↓reduceIte]; rat_decide)

theorem maj3_sharp_kalai :
    E maj3 = 0 ∧
    fourierWeight maj3 1 = 3 / 4 ∧
    condorcetProbRational maj3 = 17 / 18 ∧
    1 - condorcetProbRational maj3 = (2 / 9 : Q) * (1 - fourierWeight maj3 1) := by
  have hE : E maj3 = 0 := by simp only [maj3, E]; rat_decide
  have hW1 : fourierWeight maj3 1 = 3 / 4 := by
    rw [fourierWeight, fourier_maj3_eq]
    simp only [sq, mul, levelSum, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    rat_decide
  have hP : condorcetProbRational maj3 = 17 / 18 := by
    rw [kalai_arrow_fourier_formula_all_n, fourier_maj3_eq]
    simp only [sq, mul, rhoWeightedSum]; rat_decide
  refine ⟨hE, hW1, hP, ?_⟩
  rw [hP, hW1]; rat_decide

theorem parity3_sharp_kalai :
    E parity3 = 0 ∧
    fourierWeight parity3 1 = 0 ∧
    condorcetProbRational parity3 = 7 / 9 ∧
    1 - condorcetProbRational parity3 = (2 / 9 : Q) * (1 - fourierWeight parity3 1) := by
  have hE : E parity3 = 0 := by simp only [parity3, chi, neg, E]; rat_decide
  have hW1 : fourierWeight parity3 1 = 0 := by
    rw [fourierWeight, fourier_parity3_eq]
    simp only [sq, mul, levelSum, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    rat_decide
  have hP : condorcetProbRational parity3 = 7 / 9 := by
    rw [kalai_arrow_fourier_formula_all_n, fourier_parity3_eq]
    simp only [sq, mul, rhoWeightedSum]; rat_decide
  refine ⟨hE, hW1, hP, ?_⟩
  rw [hP, hW1]; rat_decide

end HypercontractivityArrow
