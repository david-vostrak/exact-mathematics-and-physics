-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Regularity.Rat
import Regularity.Graph

/-!
# THEOREM 1: Universal Choice-Free Szemerédi Regularity Lemma (`Init`-Only)

Constructive energy-increment proof of Szemerédi's Regularity Lemma over exact
rationals `Q` with explicit computable tower bound `szemerediBound ε m0`,
zero `Real`, zero `Classical.choice`, and zero `sorry`.
-/

namespace Regularity

/-! ### Explicit Tower Bound & Common Refinement Step -/

/-- One step of the refinement tower: `k ↦ k * 2^(2k)`. -/
def towerStep (k : Nat) : Nat := k * 2 ^ (2 * k)

/-- Iterated tower bound after `s` refinement rounds starting from `k`. -/
def towerIter : Nat → Nat → Nat
  | 0, k => k
  | s + 1, k => towerIter s (towerStep k)

/-- Maximum number of energy-increment rounds for tolerance `ε > 0`. -/
def szemerediSteps (ε : Q) : Nat :=
  Q.ceilNat (1 / (Q.sq (Q.sq ε) * ε))

/-- Explicit computable upper bound `M(ε, m0)` on the number of parts. -/
def szemerediBound (ε : Q) (m0 : Nat) : Nat :=
  towerIter (szemerediSteps ε) (2 * m0)

theorem pow2_pos (m : Nat) : 0 < 2 ^ m := Nat.pow_pos (Nat.succ_pos 1)

theorem le_towerStep (k : Nat) : k ≤ towerStep k := by
  unfold towerStep
  have h1 : 1 ≤ 2 ^ (2 * k) := pow2_pos (2 * k)
  calc k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * 2 ^ (2 * k) := Nat.mul_le_mul_left k h1

theorem towerIter_ge (s k : Nat) : k ≤ towerIter s k := by
  induction s generalizing k with
  | zero => exact Nat.le_refl k
  | succ s ih => exact Nat.le_trans (le_towerStep k) (ih (towerStep k))

/-- Left irregular witness subset `A_{i,j} ⊆ V_i` (or empty if `(V_i, V_j)` is ε-regular). -/
def witLeft {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k)
    (i j : Fin k) : Fin n → Bool :=
  match findIrregularWitness G ε (partSet c i) (partSet c j) with
  | some (A, _) => A
  | none => fun _ => false

/-- Right irregular witness subset `B_{i,j} ⊆ V_j` (or empty if `(V_i, V_j)` is ε-regular). -/
def witRight {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k)
    (i j : Fin k) : Fin n → Bool :=
  match findIrregularWitness G ε (partSet c i) (partSet c j) with
  | some (_, B) => B
  | none => fun _ => false

/-- The `2k` witness-membership bits for vertex `v` in part `i`. -/
def refineBits {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k)
    (i : Fin k) (v : Fin n) (t : Fin (2 * k)) : Bool :=
  if h : t.val < k then
    witLeft G ε c i ⟨t.val, h⟩ v
  else
    witRight G ε c ⟨t.val - k, by
      have ht := t.isLt
      have hge : k ≤ t.val := Nat.le_of_not_lt h
      exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (Nat.two_mul k)))⟩ i v

/-- Simultaneous common refinement of `c` along all `k^2` irregular witness pairs. -/
def refineStep {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k) :
    Fin n → Fin (towerStep k) :=
  fun v =>
    let i := c v
    let m := setToMask (2 * k) (refineBits G ε c i v)
    ⟨i.val * 2 ^ (2 * k) + m, by
      have hm : m < 2 ^ (2 * k) := setToMask_lt (2 * k) _
      have hi : i.val + 1 ≤ k := i.isLt
      have hmul : (i.val + 1) * 2 ^ (2 * k) ≤ k * 2 ^ (2 * k) :=
        Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm _) hmul⟩

theorem div_lt_of_lt_mul_clean {a b c : Nat} (_hb : 0 < b) (h : a < c * b) : a / b < c := by
  by_cases hlt : a / b < c
  · exact hlt
  · have hge : c ≤ a / b := Nat.le_of_not_lt hlt
    have hmul : c * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
    have hle : (a / b) * b ≤ a := by rw [Nat.mul_comm]; exact Nat.mul_div_le a b
    exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans hmul hle)) (Nat.lt_irrefl a)

/-- Projection from the refined parts back to the parent parts. -/
def refineProj (k : Nat) (x : Fin (towerStep k)) : Fin k :=
  ⟨x.val / 2 ^ (2 * k), div_lt_of_lt_mul_clean (pow2_pos (2 * k)) x.isLt⟩

theorem refineStep_refines {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k) :
    Refines (refineStep G ε c) c (refineProj k) := by
  intro v
  apply Fin.ext
  unfold refineProj refineStep
  dsimp only
  have hm : setToMask (2 * k) (refineBits G ε c (c v) v) < 2 ^ (2 * k) :=
    setToMask_lt (2 * k) _
  have hpos : 0 < 2 ^ (2 * k) := pow2_pos (2 * k)
  rw [Nat.mul_comm (c v).val (2 ^ (2 * k)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hm, Nat.add_zero]

theorem refineStep_mod {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k) (v : Fin n) :
    (refineStep G ε c v).val % 2 ^ (2 * k) =
    setToMask (2 * k) (refineBits G ε c (c v) v) := by
  unfold refineStep
  dsimp only
  have hm : setToMask (2 * k) (refineBits G ε c (c v) v) < 2 ^ (2 * k) :=
    setToMask_lt (2 * k) _
  rw [Nat.mul_comm (c v).val (2 ^ (2 * k)), Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

theorem refineStep_respects_witLeft {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k)
    (i j : Fin k) :
    RespectsSubset (refineStep G ε c) (refineProj k) i (witLeft G ε c i j)
      (fun x => maskToSet (2 * k) (x.val % 2 ^ (2 * k))
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left k (Nat.succ_pos 1))⟩) := by
  intro x hx v hv
  have hcv : c v = i := by rw [← refineStep_refines G ε c v, hv, hx]
  have hmod : x.val % 2 ^ (2 * k) = setToMask (2 * k) (refineBits G ε c i v) := by
    rw [← hv, refineStep_mod, hcv]
  dsimp only
  rw [hmod, maskToSet_setToMask]
  unfold refineBits
  have hj : j.val < k := j.isLt
  simp only [hj, dite_true]

theorem refineStep_respects_witRight {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k)
    (i j : Fin k) :
    RespectsSubset (refineStep G ε c) (refineProj k) j (witRight G ε c i j)
      (fun x => maskToSet (2 * k) (x.val % 2 ^ (2 * k))
        ⟨k + i.val, by rw [Nat.two_mul]; exact Nat.add_lt_add_left i.isLt k⟩) := by
  intro x hx v hv
  have hcv : c v = j := by rw [← refineStep_refines G ε c v, hv, hx]
  have hmod : x.val % 2 ^ (2 * k) = setToMask (2 * k) (refineBits G ε c j v) := by
    rw [← hv, refineStep_mod, hcv]
  dsimp only
  rw [hmod, maskToSet_setToMask]
  unfold refineBits
  have hnot : ¬ (k + i.val < k) := Nat.not_lt.mpr (Nat.le_add_right k i.val)
  simp only [hnot, dite_false]
  have hsub : k + i.val - k = i.val := Nat.add_sub_cancel_left k i.val
  have hfin : (⟨k + i.val - k, by
      have ht : k + i.val < 2 * k := by rw [Nat.two_mul]; exact Nat.add_lt_add_left i.isLt k
      have hge : k ≤ k + i.val := Nat.le_add_right k i.val
      exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (Nat.two_mul k)))⟩ : Fin k) = i :=
    Fin.ext hsub
  rw [hfin]

/-! ### Global One-Step Energy Increment -/

theorem totalPairEnergy_refineStep_ge {n k : Nat} (G : SimpleGraph n) {ε : Q} (hε : 0 < ε)
    (c : Fin n → Fin k) :
    totalPairEnergy G c + Q.sq (Q.sq ε) * Q.ofNat (irregularWeight G ε c) ≤
    totalPairEnergy G (refineStep G ε c) := by
  let c' := refineStep G ε c
  let π := refineProj k
  have href : Refines c' c π := refineStep_refines G ε c
  have hpair : ∀ i j : Fin k,
      pairEnergy G (partSet c i) (partSet c j) +
      Q.sq (Q.sq ε) * (if isEpsRegularBool G ε (partSet c i) (partSet c j) then 0
                       else cardQ (partSet c i) * cardQ (partSet c j)) ≤
      Q.sumQ (finList (towerStep k)) (fun i' => Q.sumQ (finList (towerStep k)) (fun j' =>
        if π i' = i ∧ π j' = j then pairEnergy G (partSet c' i') (partSet c' j') else 0)) := by
    intro i j
    cases hreg : isEpsRegularBool G ε (partSet c i) (partSet c j)
    · simp only [Bool.false_eq_true, ite_false]
      unfold isEpsRegularBool at hreg
      cases hfind : findIrregularWitness G ε (partSet c i) (partSet c j) with
      | none => rw [hfind] at hreg; exact Bool.noConfusion hreg
      | some p =>
        have hwit : IsIrregWitness G ε (partSet c i) (partSet c j) p.1 p.2 :=
          findIrregularWitness_some hfind
        have hAeq : witLeft G ε c i j = p.1 := by unfold witLeft; rw [hfind]
        have hBeq : witRight G ε c i j = p.2 := by unfold witRight; rw [hfind]
        have hA := refineStep_respects_witLeft G ε c i j
        have hB := refineStep_respects_witRight G ε c i j
        rw [hAeq] at hA
        rw [hBeq] at hB
        exact energy_increment_of_irregular_pair G hε href i j p.1 p.2 hwit _ _ hA hB
    · simp only [ite_true, Q.mul_zero, Q.add_zero]
      exact fiber_energy_ge G href i j
  have hsum := Q.sumQ_le_sumQ (finList k) _ _ (fun i _ => Q.sumQ_le_sumQ (finList k) _ _ (fun j _ => hpair i j))
  rw [sumQ_fiber2] at hsum
  have hlhs : Q.sumQ (finList k) (fun i => Q.sumQ (finList k) (fun j =>
      pairEnergy G (partSet c i) (partSet c j) +
      Q.sq (Q.sq ε) * (if isEpsRegularBool G ε (partSet c i) (partSet c j) then 0
                       else cardQ (partSet c i) * cardQ (partSet c j)))) =
      totalPairEnergy G c + Q.sq (Q.sq ε) * Q.ofNat (irregularWeight G ε c) := by
    have hsplit : ∀ i : Fin k,
        Q.sumQ (finList k) (fun j =>
          pairEnergy G (partSet c i) (partSet c j) +
          Q.sq (Q.sq ε) * (if isEpsRegularBool G ε (partSet c i) (partSet c j) then 0
                           else cardQ (partSet c i) * cardQ (partSet c j))) =
        Q.sumQ (finList k) (fun j => pairEnergy G (partSet c i) (partSet c j)) +
        Q.sq (Q.sq ε) * Q.sumQ (finList k) (fun j =>
          if isEpsRegularBool G ε (partSet c i) (partSet c j) then 0
          else cardQ (partSet c i) * cardQ (partSet c j)) := by
      intro i
      rw [Q.sumQ_add, Q.sumQ_mul_left]
    rw [Q.sumQ_eq_of_eq _ _ _ (fun i _ => hsplit i), Q.sumQ_add, Q.sumQ_mul_left]
    unfold totalPairEnergy irregularWeight
    congr 2
    rw [Q.ofNat_sumNat]
    apply Q.sumQ_eq_of_eq; intro i _
    rw [Q.ofNat_sumNat]
    apply Q.sumQ_eq_of_eq; intro j _
    cases isEpsRegularBool G ε (partSet c i) (partSet c j)
    · simp only [Bool.false_eq_true, ite_false]; unfold cardQ; rw [Q.ofNat_mul]
    · simp only [ite_true]; rfl
  rw [hlhs] at hsum
  exact hsum

theorem energy_step_increment {n k : Nat} (G : SimpleGraph n) {ε : Q} (hε : 0 < ε)
    (c : Fin n → Fin k)
    (hirreg : ε * (Q.ofNat n * Q.ofNat n) < Q.ofNat (irregularWeight G ε c)) :
    partitionEnergy G c + Q.sq (Q.sq ε) * ε ≤ partitionEnergy G (refineStep G ε c) := by
  have hn_pos : 0 < n := by
    cases n with
    | zero =>
      have hw0 : irregularWeight G ε c = 0 := by
        unfold irregularWeight
        apply sumNat_eq_zero_of_all_zero; intro i _
        apply sumNat_eq_zero_of_all_zero; intro j _
        have hc0 : card (partSet c i) = 0 := Nat.eq_zero_of_le_zero (card_le_n _)
        simp [hc0]
      rw [hw0, Q.ofNat_zero, Q.zero_mul, Q.mul_zero] at hirreg
      exact absurd hirreg (Q.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
  have hn2_pos : 0 < Q.ofNat n * Q.ofNat n := Q.mul_pos (Q.ofNat_pos hn_pos) (Q.ofNat_pos hn_pos)
  have htot := totalPairEnergy_refineStep_ge G hε c
  have hterm : Q.sq (Q.sq ε) * (ε * (Q.ofNat n * Q.ofNat n)) ≤
      Q.sq (Q.sq ε) * Q.ofNat (irregularWeight G ε c) :=
    Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hirreg) (Q.sq_nonneg _)
  have h1 : totalPairEnergy G c + Q.sq (Q.sq ε) * ε * (Q.ofNat n * Q.ofNat n) ≤
      totalPairEnergy G (refineStep G ε c) := by
    have hassoc : Q.sq (Q.sq ε) * ε * (Q.ofNat n * Q.ofNat n) =
        Q.sq (Q.sq ε) * (ε * (Q.ofNat n * Q.ofNat n)) := Q.mul_assoc _ _ _
    rw [hassoc]
    exact Q.le_trans (Q.add_le_add_left hterm _) htot
  have hdiv := Q.div_le_div_of_nonneg_right h1 (Q.le_of_lt hn2_pos)
  rw [← Q.div_add_div_same, Q.mul_div_cancel _ (Q.ne_of_gt hn2_pos)] at hdiv
  unfold partitionEnergy
  simp only [hn_ne, ite_false]
  exact hdiv

/-! ### Finite-Step Energy-Increment Induction -/

theorem regularity_iter {n : Nat} (G : SimpleGraph n) {ε : Q} (hε : 0 < ε) :
    ∀ (steps k : Nat) (c : Fin n → Fin k),
      (∃ (k' : Nat) (c' : Fin n → Fin k'),
        k ≤ k' ∧ k' ≤ towerIter steps k ∧
        diagSqWeight c' ≤ diagSqWeight c ∧
        Q.ofNat (irregularWeight G ε c') ≤ ε * (Q.ofNat n * Q.ofNat n))
      ∨
      (∃ (cEnd : Fin n → Fin (towerIter steps k)),
        partitionEnergy G c + Q.ofNat steps * (Q.sq (Q.sq ε) * ε) ≤ partitionEnergy G cEnd)
  | 0, k, c => Or.inr ⟨c, by
      show partitionEnergy G c + 0 * (Q.sq (Q.sq ε) * ε) ≤ partitionEnergy G c
      rw [Q.zero_mul, Q.add_zero]
      exact Q.le_refl _⟩
  | steps + 1, k, c => by
    by_cases hreg : Q.ofNat (irregularWeight G ε c) ≤ ε * (Q.ofNat n * Q.ofNat n)
    · exact Or.inl ⟨k, c, Nat.le_refl k, towerIter_ge (steps + 1) k, Nat.le_refl _, hreg⟩
    · have hirreg : ε * (Q.ofNat n * Q.ofNat n) < Q.ofNat (irregularWeight G ε c) :=
        Q.lt_of_not_le hreg
      let c1 := refineStep G ε c
      have hdiag1 : diagSqWeight c1 ≤ diagSqWeight c :=
        diag_sq_refinement_le (refineStep_refines G ε c)
      have henergy1 : partitionEnergy G c + Q.sq (Q.sq ε) * ε ≤ partitionEnergy G c1 :=
        energy_step_increment G hε c hirreg
      cases regularity_iter G hε steps (towerStep k) c1 with
      | inl hgood =>
        rcases hgood with ⟨k', c', hk_lb, hk_ub, hdiag', hirreg'⟩
        exact Or.inl ⟨k', c', Nat.le_trans (le_towerStep k) hk_lb, hk_ub,
          Nat.le_trans hdiag' hdiag1, hirreg'⟩
      | inr hinc =>
        rcases hinc with ⟨cEnd, hEnd⟩
        refine Or.inr ⟨cEnd, ?_⟩
        have hstep_eq : partitionEnergy G c + Q.ofNat (steps + 1) * (Q.sq (Q.sq ε) * ε) =
            (partitionEnergy G c + Q.sq (Q.sq ε) * ε) + Q.ofNat steps * (Q.sq (Q.sq ε) * ε) := by
          rw [Q.ofNat_add, Q.ofNat_one, Q.right_distrib, Q.one_mul]
          ac_rfl
        rw [hstep_eq]
        exact Q.le_trans (Q.add_le_add_right henergy1 _) hEnd

/-! ### Initial Balanced Modulo Partition -/

/-- Balanced initial partition assigning vertex `v` to `v.val % m`. -/
def initModPartition (n m : Nat) (hm : 0 < m) : Fin n → Fin m :=
  fun v => ⟨v.val % m, Nat.mod_lt v.val hm⟩

def countMod (n m r : Nat) : Nat :=
  Q.sumNat (List.range n) (fun x => if x % m = r then 1 else 0)

theorem countMod_eq (n m r : Nat) (hm : 0 < m) (hr : r < m) :
    countMod n m r = n / m + (if r < n % m then 1 else 0) := by
  induction n with
  | zero =>
    unfold countMod
    simp [Q.sumNat, Nat.zero_div, Nat.zero_mod]
  | succ k ih =>
    unfold countMod at ih ⊢
    rw [List.range_succ, Q.sumNat_append]
    simp only [Q.sumNat, Nat.add_zero]
    rw [ih]
    have hmod_lt : k % m < m := Nat.mod_lt k hm
    by_cases hwrap : k % m + 1 < m
    · have hdiv : (k + 1) / m = k / m := by
        have h1 : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have h2 : k + 1 = m * (k / m) + (k % m + 1) := by rw [← Nat.add_assoc, ← h1]
        rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt hwrap, Nat.add_zero]
      have hrem : (k + 1) % m = k % m + 1 := by
        have h1 : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have h2 : k + 1 = m * (k / m) + (k % m + 1) := by rw [← Nat.add_assoc, ← h1]
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      rw [hdiv, hrem]
      by_cases hlt : r < k % m
      · have hne : k % m ≠ r := Nat.ne_of_gt hlt
        have hlt2 : r < k % m + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hne, hlt2]
      · by_cases heq : k % m = r
        · subst heq
          have hlt2 : k % m < k % m + 1 := Nat.lt_succ_self _
          simp [hlt, hlt2]
        · have hgt : k % m < r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) heq
          have hnot2 : ¬ (r < k % m + 1) := Nat.not_lt.mpr hgt
          simp [hlt, heq, hnot2]
    · have hEqm : k % m + 1 = m := Nat.le_antisymm hmod_lt (Nat.le_of_not_lt hwrap)
      have h2 : k + 1 = m * (k / m + 1) := by
        calc k + 1 = m * (k / m) + k % m + 1 := by rw [Nat.div_add_mod]
          _ = m * (k / m) + (k % m + 1) := Nat.add_assoc _ _ _
          _ = m * (k / m) + m := by rw [hEqm]
          _ = m * (k / m + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hdiv : (k + 1) / m = k / m + 1 := by
        rw [h2, Nat.mul_div_cancel_left _ hm]
      have hrem : (k + 1) % m = 0 := by
        rw [h2, Nat.mul_mod_right]
      rw [hdiv, hrem]
      have hnot0 : ¬ (r < 0) := Nat.not_lt_zero r
      simp only [hnot0, ite_false, Nat.add_zero]
      have hrle : r ≤ k % m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hr hEqm.symm)
      by_cases hlt : r < k % m
      · have hne : k % m ≠ r := Nat.ne_of_gt hlt
        simp [hlt, hne]
      · have heq : k % m = r := Nat.le_antisymm (Nat.le_of_not_lt hlt) hrle
        simp [heq]

theorem sumNat_finList_eq_range (n : Nat) (f : Nat → Nat) :
    Q.sumNat (finList n) (fun v => f v.val) = Q.sumNat (List.range n) f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finList at ih ⊢
    rw [List.finRange_succ_last, Q.sumNat_append, List.range_succ, Q.sumNat_append]
    simp only [Q.sumNat, Nat.add_zero]
    congr 1
    have hmap : Q.sumNat ((List.finRange k).map Fin.castSucc) (fun v => f v.val) =
        Q.sumNat (List.finRange k) (fun v => f v.val) := by
      clear ih
      induction List.finRange k with
      | nil => rfl
      | cons x xs ihx => simp only [List.map_cons, Q.sumNat, Fin.val_castSucc, ihx]
    rw [hmap, ih]

theorem initModPartition_part_le (n m : Nat) (hm : 0 < m) (i : Fin m) :
    card (partSet (initModPartition n m hm) i) ≤ n / m + 1 := by
  unfold card partSet initModPartition
  have h1 : Q.sumNat (finList n) (fun v => if decide ((⟨v.val % m, Nat.mod_lt v.val hm⟩ : Fin m) = i) then 1 else 0) =
      Q.sumNat (finList n) (fun v => if v.val % m = i.val then 1 else 0) := by
    apply Q.sumNat_eq_of_eq; intro v _
    by_cases h : v.val % m = i.val
    · simp [h]
    · simp [h, Fin.ext_iff]
  rw [h1, sumNat_finList_eq_range n (fun x => if x % m = i.val then 1 else 0)]
  change countMod n m i.val ≤ n / m + 1
  rw [countMod_eq n m i.val hm i.isLt]
  by_cases h : i.val < n % m
  · simp [h]
  · simp [h]

theorem initModPartition_diagSq_le (n m : Nat) (hm : 0 < m) :
    diagSqWeight (initModPartition n m hm) ≤ (n / m + 1) * n := by
  unfold diagSqWeight
  have h1 : Q.sumNat (finList m) (fun i =>
      card (partSet (initModPartition n m hm) i) * card (partSet (initModPartition n m hm) i)) ≤
      Q.sumNat (finList m) (fun i => (n / m + 1) * card (partSet (initModPartition n m hm) i)) := by
    apply Q.sumNat_le_sumNat; intro i _
    exact Nat.mul_le_mul_right _ (initModPartition_part_le n m hm i)
  rw [Q.sumNat_mul_left, sum_partSet_card] at h1
  exact h1

theorem initModPartition_balanced_diagSq (n m0 : Nat) (hm0 : 0 < m0) (hn : 2 * m0 ≤ n) :
    Q.ofNat (diagSqWeight (initModPartition n (2 * m0) (Nat.mul_pos (Nat.succ_pos 1) hm0))) ≤
    Q.ofNat n * Q.ofNat n / Q.ofNat m0 := by
  have h2m : 0 < 2 * m0 := Nat.mul_pos (Nat.succ_pos 1) hm0
  have hle := initModPartition_diagSq_le n (2 * m0) h2m
  have hq : 1 ≤ n / (2 * m0) := (Nat.le_div_iff_mul_le h2m).mpr (by rw [Nat.one_mul]; exact hn)
  have h2q : n / (2 * m0) + 1 ≤ 2 * (n / (2 * m0)) := by
    calc n / (2 * m0) + 1 ≤ n / (2 * m0) + n / (2 * m0) := Nat.add_le_add_left hq _
      _ = 2 * (n / (2 * m0)) := (Nat.two_mul _).symm
  have hprod : (n / (2 * m0) + 1) * m0 ≤ n := by
    calc (n / (2 * m0) + 1) * m0
        ≤ 2 * (n / (2 * m0)) * m0 := Nat.mul_le_mul_right m0 h2q
      _ = 2 * m0 * (n / (2 * m0)) := by rw [Nat.mul_assoc, Nat.mul_comm (n / (2 * m0)) m0, ← Nat.mul_assoc]
      _ ≤ n := Nat.mul_div_le n (2 * m0)
  have hnat : diagSqWeight (initModPartition n (2 * m0) h2m) * m0 ≤ n * n := by
    calc diagSqWeight (initModPartition n (2 * m0) h2m) * m0
        ≤ (n / (2 * m0) + 1) * n * m0 := Nat.mul_le_mul_right m0 hle
      _ = (n / (2 * m0) + 1) * m0 * n := by rw [Nat.mul_assoc, Nat.mul_comm n m0, ← Nat.mul_assoc]
      _ ≤ n * n := Nat.mul_le_mul_right n hprod
  rw [Q.le_div_iff (Q.ofNat_pos hm0), ← Q.ofNat_mul, ← Q.ofNat_mul]
  exact (Q.ofNat_le _ _).mpr hnat

/-! ### THEOREM 1: Universal Choice-Free Szemerédi Regularity Lemma -/

/-- **THEOREM 1 (Szemerédi Regularity Lemma, Universal Form):**
For every rational `ε > 0`, every `m0 ≥ 1`, and every finite graph `G` on `n` vertices,
there exists a partition `c : Fin n → Fin k` with `2 * m0 ≤ k ≤ szemerediBound ε m0`
such that:
1. Total weight of non-ε-regular pairs is at most `ε * n^2`.
2. Diagonal weight satisfies `∑_i |V_i|^2 ≤ (n / (2*m0) + 1) * n`. -/
theorem szemeredi_regularity_lemma {n : Nat} (G : SimpleGraph n)
    {ε : Q} (hε : 0 < ε) (m0 : Nat) (hm0 : 0 < m0) :
    ∃ (k : Nat) (c : Fin n → Fin k),
      2 * m0 ≤ k ∧ k ≤ szemerediBound ε m0 ∧
      diagSqWeight c ≤ (n / (2 * m0) + 1) * n ∧
      Q.ofNat (irregularWeight G ε c) ≤ ε * (Q.ofNat n * Q.ofNat n) := by
  have h2m : 0 < 2 * m0 := Nat.mul_pos (Nat.succ_pos 1) hm0
  let c0 := initModPartition n (2 * m0) h2m
  let steps := szemerediSteps ε
  cases regularity_iter G hε steps (2 * m0) c0 with
  | inl hgood =>
    rcases hgood with ⟨k', c', hk_lb, hk_ub, hdiag, hirreg⟩
    exact ⟨k', c', hk_lb, hk_ub, Nat.le_trans hdiag (initModPartition_diagSq_le n (2 * m0) h2m), hirreg⟩
  | inr hbad =>
    rcases hbad with ⟨cEnd, hEnd⟩
    have hε5_pos : 0 < Q.sq (Q.sq ε) * ε :=
      Q.mul_pos (Q.sq_pos_of_pos (Q.sq_pos_of_pos hε)) hε
    have hlt : 1 / (Q.sq (Q.sq ε) * ε) < Q.ofNat steps := Q.lt_ceilNat _
    have h1lt : (1 : Q) < Q.ofNat steps * (Q.sq (Q.sq ε) * ε) :=
      (Q.div_lt_iff hε5_pos).mp hlt
    have hc0_nn : 0 ≤ partitionEnergy G c0 := partitionEnergy_nonneg G c0
    have hstep_le : Q.ofNat steps * (Q.sq (Q.sq ε) * ε) ≤ partitionEnergy G cEnd := by
      have h0 : Q.ofNat steps * (Q.sq (Q.sq ε) * ε) ≤
          partitionEnergy G c0 + Q.ofNat steps * (Q.sq (Q.sq ε) * ε) := by
        have := Q.add_le_add_right hc0_nn (Q.ofNat steps * (Q.sq (Q.sq ε) * ε))
        rw [Q.zero_add] at this
        exact this
      exact Q.le_trans h0 hEnd
    have h1lt1 : (1 : Q) < 1 :=
      Q.lt_of_lt_of_le (Q.lt_of_lt_of_le h1lt hstep_le) (partitionEnergy_le_one G cEnd)
    exact absurd h1lt1 (Q.lt_irrefl 1)

/-- **THEOREM 1b (Szemerédi Regularity Lemma with Clean `n^2 / m0` Diagonal Bound):**
Whenever `2 * m0 ≤ n`, the partition from Theorem 1 satisfies `∑_i |V_i|^2 ≤ n^2 / m0`. -/
theorem szemeredi_regularity_balanced {n : Nat} (G : SimpleGraph n)
    {ε : Q} (hε : 0 < ε) (m0 : Nat) (hm0 : 0 < m0) (hn : 2 * m0 ≤ n) :
    ∃ (k : Nat) (c : Fin n → Fin k),
      2 * m0 ≤ k ∧ k ≤ szemerediBound ε m0 ∧
      Q.ofNat (diagSqWeight c) ≤ Q.ofNat n * Q.ofNat n / Q.ofNat m0 ∧
      Q.ofNat (irregularWeight G ε c) ≤ ε * (Q.ofNat n * Q.ofNat n) := by
  have h2m : 0 < 2 * m0 := Nat.mul_pos (Nat.succ_pos 1) hm0
  let c0 := initModPartition n (2 * m0) h2m
  let steps := szemerediSteps ε
  cases regularity_iter G hε steps (2 * m0) c0 with
  | inl hgood =>
    rcases hgood with ⟨k', c', hk_lb, hk_ub, hdiag, hirreg⟩
    refine ⟨k', c', hk_lb, hk_ub, ?_, hirreg⟩
    exact Q.le_trans ((Q.ofNat_le _ _).mpr hdiag) (initModPartition_balanced_diagSq n m0 hm0 hn)
  | inr hbad =>
    rcases hbad with ⟨cEnd, hEnd⟩
    have hε5_pos : 0 < Q.sq (Q.sq ε) * ε :=
      Q.mul_pos (Q.sq_pos_of_pos (Q.sq_pos_of_pos hε)) hε
    have hlt : 1 / (Q.sq (Q.sq ε) * ε) < Q.ofNat steps := Q.lt_ceilNat _
    have h1lt : (1 : Q) < Q.ofNat steps * (Q.sq (Q.sq ε) * ε) :=
      (Q.div_lt_iff hε5_pos).mp hlt
    have hc0_nn : 0 ≤ partitionEnergy G c0 := partitionEnergy_nonneg G c0
    have hstep_le : Q.ofNat steps * (Q.sq (Q.sq ε) * ε) ≤ partitionEnergy G cEnd := by
      have h0 : Q.ofNat steps * (Q.sq (Q.sq ε) * ε) ≤
          partitionEnergy G c0 + Q.ofNat steps * (Q.sq (Q.sq ε) * ε) := by
        have := Q.add_le_add_right hc0_nn (Q.ofNat steps * (Q.sq (Q.sq ε) * ε))
        rw [Q.zero_add] at this
        exact this
      exact Q.le_trans h0 hEnd
    have h1lt1 : (1 : Q) < 1 :=
      Q.lt_of_lt_of_le (Q.lt_of_lt_of_le h1lt hstep_le) (partitionEnergy_le_one G cEnd)
    exact absurd h1lt1 (Q.lt_irrefl 1)

end Regularity
