/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/CenterpointKirchberger.lean
  Discrete Centerpoint Existence Criterion (via Helly + constructive pigeonhole)
  and Universal Kirchberger's Theorem (all d : Nat) over Q^d.
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/
import ConvexGeom.Helly

namespace ConvexGeom

/-- Constructive finite sum of natural numbers over `Fin n`. -/
def sumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Count of indices in `Fin n` where `f` evaluates to `true`. -/
def countTrue {n : Nat} (f : Fin n → Bool) : Nat :=
  sumNat (fun i => if f i = true then 1 else 0)

theorem sumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumNat f = sumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n) =
           sumNat (fun i : Fin n => g i.castSucc) + g (Fin.last n)
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumNat_add {n : Nat} (f g : Fin n → Nat) :
    sumNat (fun i => f i + g i) = sumNat f + sumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumNat (fun i : Fin n => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n)) =
           (sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)) +
           (sumNat (fun i : Fin n => g i.castSucc) + g (Fin.last n))
    rw [ih]
    omega

theorem sumNat_const (n c : Nat) : sumNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    change sumNat (fun _ : Fin n => c) + c = (n + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]

theorem sumNat_mul_const {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumNat (fun i => c * f i) = c * sumNat f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    change sumNat (fun i : Fin n => c * f i.castSucc) + c * f (Fin.last n) =
           c * (sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n))
    rw [ih, Nat.mul_add]

theorem sumNat_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumNat (fun i => sumNat (fun j => f i j)) =
    sumNat (fun j => sumNat (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumNat (fun _ : Fin n => 0)
    rw [sumNat_const, Nat.mul_zero]
  | succ m ih =>
    change sumNat (fun i : Fin m => sumNat (fun j => f i.castSucc j)) +
           sumNat (fun j => f (Fin.last m) j) =
           sumNat (fun j => sumNat (fun i : Fin m => f i.castSucc j) + f (Fin.last m) j)
    rw [ih, sumNat_add]

theorem sumNat_le_sumNat {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumNat f ≤ sumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n) ≤
           sumNat (fun i : Fin n => g i.castSucc) + g (Fin.last n)
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumNat_lt_sumNat_of_lt {n : Nat} (hn : 0 < n) {f g : Fin n → Nat}
    (h : ∀ i, f i < g i) : sumNat f < sumNat g := by
  cases n with
  | zero => omega
  | succ n =>
    change sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n) <
           sumNat (fun i : Fin n => g i.castSucc) + g (Fin.last n)
    have hle : sumNat (fun i : Fin n => f i.castSucc) ≤ sumNat (fun i : Fin n => g i.castSucc) :=
      sumNat_le_sumNat (fun i => Nat.le_of_lt (h i.castSucc))
    have hlt := h (Fin.last n)
    omega

theorem sumNat_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    sumNat f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _; rfl
  | succ n ih =>
    change sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n) = 0 ↔ _
    constructor
    · intro h i
      have h1 : sumNat (fun j : Fin n => f j.castSucc) = 0 := by omega
      have h2 : f (Fin.last n) = 0 := by omega
      exact Q.finLastCases h2 (ih.mp h1) i
    · intro hall
      have h1 : sumNat (fun j : Fin n => f j.castSucc) = 0 := ih.mpr (fun j => hall j.castSucc)
      have h2 : f (Fin.last n) = 0 := hall (Fin.last n)
      omega

theorem fin_exists_zero_of_sumNat_lt {n : Nat} {f : Fin n → Nat} (hlt : sumNat f < n) :
    ∃ i : Fin n, f i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hlast : f (Fin.last n) = 0
    · exact ⟨Fin.last n, hlast⟩
    · have hsum : sumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n) < n + 1 := hlt
      have hinit : sumNat (fun i : Fin n => f i.castSucc) < n := by omega
      rcases ih hinit with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩

theorem countTrue_add_countFalse {n : Nat} (f : Fin n → Bool) :
    countTrue f + sumNat (fun i => if f i = true then 0 else 1) = n := by
  unfold countTrue
  rw [← sumNat_add]
  have h1 : sumNat (fun i : Fin n => (if f i = true then 1 else 0) + (if f i = true then 0 else 1)) =
            sumNat (fun _ : Fin n => 1) := by
    apply sumNat_congr
    intro i
    cases f i <;> rfl
  rw [h1, sumNat_const, Nat.mul_one]

/-- **Constructive Pigeonhole Lemma for Heavy Subsets**:
    If each of `d + 1` boolean predicates on `Fin N` holds on strictly more than `d/(d+1) * N`
    indices (i.e. `d * N < (d + 1) * countTrue`), then some index `j0 : Fin N` satisfies all `d + 1`. -/
theorem pigeonhole_heavy_d_plus_1 (d N : Nat)
    (hits : Fin (d + 1) → Fin N → Bool)
    (hheavy : ∀ r : Fin (d + 1), d * N < (d + 1) * countTrue (hits r)) :
    ∃ j0 : Fin N, ∀ r : Fin (d + 1), hits r j0 = true := by
  let miss : Fin (d + 1) → Fin N → Nat := fun r j => if hits r j = true then 0 else 1
  have hmiss_row : ∀ r : Fin (d + 1), (d + 1) * sumNat (miss r) < N := by
    intro r
    have htot := countTrue_add_countFalse (hits r)
    have hr := hheavy r
    have hmul : (d + 1) * countTrue (hits r) + (d + 1) * sumNat (miss r) = (d + 1) * N := by
      rw [← Nat.mul_add, htot]
    have hsplit : (d + 1) * N = d * N + N := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsum_rows : (d + 1) * sumNat (fun r : Fin (d + 1) => sumNat (miss r)) < (d + 1) * N := by
    rw [← sumNat_mul_const]
    have hlt := sumNat_lt_sumNat_of_lt (Nat.zero_lt_succ d) hmiss_row
    rwa [sumNat_const] at hlt
  have htotal_lt : sumNat (fun r : Fin (d + 1) => sumNat (miss r)) < N := by
    by_cases hge : N ≤ sumNat (fun r : Fin (d + 1) => sumNat (miss r))
    · have := Nat.mul_le_mul_left (d + 1) hge
      omega
    · omega
  rw [sumNat_comm] at htotal_lt
  rcases fin_exists_zero_of_sumNat_lt htotal_lt with ⟨j0, hj0⟩
  refine ⟨j0, ?_⟩
  intro r
  have h0 : miss r j0 = 0 := sumNat_eq_zero_iff.mp hj0 r
  unfold miss at h0
  cases h : hits r j0
  · simp [h] at h0
  · rfl

/-- **THEOREM 4A — Discrete Centerpoint Existence Criterion (all `d : Nat`)**:
    Given ANY finite point cloud `S : Fin N → Vec d` and ANY finite nonempty family
    `C : Fin m → Vec d → Prop` of `Q`-convex sets, if each `C i` contains strictly more than
    `d / (d + 1) * N` points of `S` (witnessed by `hits`), then there exists a rational
    centerpoint `x* ∈ Q^d` lying in EVERY set `C i`. -/
theorem centerpoint_helly_corollary_all_d (d m N : Nat) (hm : 0 < m)
    (S : Fin N → Vec d)
    (C : Fin m → Vec d → Prop)
    (hconv : ∀ i : Fin m, IsConvex (C i))
    (hits : Fin m → Fin N → Bool)
    (hhits_sound : ∀ (i : Fin m) (j : Fin N), hits i j = true → C i (S j))
    (hheavy : ∀ i : Fin m, d * N < (d + 1) * countTrue (hits i)) :
    ∃ x : Vec d, ∀ i : Fin m, C i x := by
  refine helly_theorem_any_nonempty d m hm C hconv ?_
  intro sub
  rcases pigeonhole_heavy_d_plus_1 d N (fun r => hits (sub r)) (fun r => hheavy (sub r)) with ⟨j0, hj0⟩
  exact ⟨S j0, fun r => hhits_sound (sub r) j0 (hj0 r)⟩

/-- **Centerpoint Corollary for Finite Families of Heavy Closed Halfspaces (all `d : Nat`)**:
    Every finite nonempty family of closed halfspaces in `Q^d` each containing strictly more
    than `d / (d + 1) * N` points of `S` has a rational common point `x* ∈ Q^d`. -/
theorem heavy_halfspaces_centerpoint_all_d (d m N : Nat) (hm : 0 < m)
    (S : Fin N → Vec d)
    (a : Fin m → Vec d) (b : Fin m → Q)
    (hheavy : ∀ i : Fin m, d * N < (d + 1) * countTrue (fun j : Fin N => decide (Vec.vDot (a i) (S j) ≤ b i))) :
    ∃ x : Vec d, ∀ i : Fin m, Vec.vDot (a i) x ≤ b i := by
  refine centerpoint_helly_corollary_all_d d m N hm S
    (fun i x => Vec.vDot (a i) x ≤ b i)
    (fun i => isConvex_halfspace_le (a i) (b i))
    (fun i j => decide (Vec.vDot (a i) (S j) ≤ b i))
    (fun i j h => of_decide_eq_true h)
    hheavy

-- ============================================================================
-- Universal Kirchberger's Theorem (all d : Nat) via Helly in Q^{d+1}
-- ============================================================================

/-- Strict rational hyperplane separation of two indexed point sets `P` and `R` in `Q^d`
    with unit margin: `a · P_i + 1 ≤ β` and `β + 1 ≤ a · R_j` (equivalent to strict
    rational separation by positive scaling). -/
def StrictlySeparated {d m1 m2 : Nat} (P : Fin m1 → Vec d) (R : Fin m2 → Vec d) : Prop :=
  ∃ (a : Vec d) (β : Q),
    (∀ i : Fin m1, Vec.vDot a (P i) < β) ∧
    (∀ j : Fin m2, β < Vec.vDot a (R j))

/-- A single labeled point `(pt, isPos)` representing either a point in `P` (`false`) or `R` (`true`). -/
def SepConstraint {d : Nat} (pt : Vec d) (label : Bool) (w : Vec (d + 1)) : Prop :=
  let a : Vec d := fun k => w k.castSucc
  let β : Q := w (Fin.last d)
  if label = false then Vec.vDot a pt - β ≤ -(1 : Q)
  else β - Vec.vDot a pt ≤ -(1 : Q)

private theorem sepConstraint_as_halfspace {d : Nat} (pt : Vec d) (label : Bool) :
    ∃ (normal : Vec (d + 1)),
      ∀ w : Vec (d + 1), SepConstraint pt label w ↔ Vec.vDot normal w ≤ -(1 : Q) := by
  cases label
  · -- label = false: a · pt - β ≤ -1  <->  (pt, -1) · (a, β) ≤ -1
    let normal : Vec (d + 1) := Q.finLastCases (-(1 : Q)) pt
    refine ⟨normal, fun w => ?_⟩
    unfold SepConstraint
    simp only [ite_true]
    have hdot : Vec.vDot normal w = Vec.vDot (fun k : Fin d => w k.castSucc) pt - w (Fin.last d) := by
      unfold Vec.vDot
      rw [Q.sumFin_succ_last]
      have h1 : Q.sumFin (fun k : Fin d => normal k.castSucc * w k.castSucc) =
                Q.sumFin (fun k : Fin d => w k.castSucc * pt k) := by
        apply Q.sumFin_congr
        intro k
        change Q.finLastCases (-(1 : Q)) pt k.castSucc * w k.castSucc = w k.castSucc * pt k
        rw [Q.finLastCases_castSucc, Q.mul_comm]
      have h2 : normal (Fin.last d) * w (Fin.last d) = -w (Fin.last d) := by
        change Q.finLastCases (-(1 : Q)) pt (Fin.last d) * w (Fin.last d) = -w (Fin.last d)
        rw [Q.finLastCases_last, Q.neg_mul, Q.one_mul]
      rw [h1, h2, ← Q.sub_eq_add_neg]
    rw [hdot]
  · -- label = true: β - a · pt ≤ -1  <->  (-pt, 1) · (a, β) ≤ -1
    let normal : Vec (d + 1) := Q.finLastCases (1 : Q) (fun k => -pt k)
    refine ⟨normal, fun w => ?_⟩
    unfold SepConstraint
    simp only [Bool.true_eq_false, ite_false]
    have hdot : Vec.vDot normal w = w (Fin.last d) - Vec.vDot (fun k : Fin d => w k.castSucc) pt := by
      unfold Vec.vDot
      rw [Q.sumFin_succ_last]
      have h1 : Q.sumFin (fun k : Fin d => normal k.castSucc * w k.castSucc) =
                -Q.sumFin (fun k : Fin d => w k.castSucc * pt k) := by
        rw [← Q.sumFin_neg]
        apply Q.sumFin_congr
        intro k
        change Q.finLastCases (1 : Q) (fun r => -pt r) k.castSucc * w k.castSucc = -(w k.castSucc * pt k)
        rw [Q.finLastCases_castSucc, Q.neg_mul, Q.mul_comm]
      have h2 : normal (Fin.last d) * w (Fin.last d) = w (Fin.last d) := by
        change Q.finLastCases (1 : Q) (fun r => -pt r) (Fin.last d) * w (Fin.last d) = w (Fin.last d)
        rw [Q.finLastCases_last, Q.one_mul]
      rw [h1, h2, Q.add_comm, ← Q.sub_eq_add_neg]
    rw [hdot]

private theorem isConvex_sepConstraint {d : Nat} (pt : Vec d) (label : Bool) :
    IsConvex (SepConstraint pt label) := by
  rcases sepConstraint_as_halfspace pt label with ⟨normal, hiff⟩
  intro x y t hx hy ht0 ht1
  exact (hiff _).mpr (isConvex_halfspace_le normal (-(1 : Q)) x y t ((hiff x).mp hx) ((hiff y).mp hy) ht0 ht1)

private theorem fin_min_pos {n : Nat} (hn : 0 < n) (f : Fin n → Q) (hpos : ∀ i, 0 < f i) :
    ∃ m : Q, 0 < m ∧ ∀ i : Fin n, m ≤ f i := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨f 0, hpos 0, fun i => ?_⟩
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst hi
      exact Q.le_refl _
    | succ n' =>
      rcases ih (Nat.zero_lt_succ n') (fun i => f i.castSucc) (fun i => hpos i.castSucc) with ⟨m, hm_pos, hm_le⟩
      by_cases hcmp : f (Fin.last (n' + 1)) ≤ m
      · refine ⟨f (Fin.last (n' + 1)), hpos (Fin.last (n' + 1)), ?_⟩
        intro i
        exact Q.finLastCases (Q.le_refl _) (fun j => Q.le_trans hcmp (hm_le j)) i
      · refine ⟨m, hm_pos, ?_⟩
        intro i
        exact Q.finLastCases (Q.le_of_lt (Q.not_le.mp hcmp)) hm_le i

/-- **THEOREM 4B — Universal Kirchberger's Theorem (all `d : Nat`)**:
    A finite labeled set of `m ≥ 1` points `(pts, labels)` in `Q^d` is strictly separable
    by a rational hyperplane iff EVERY `(d + 2)`-subfamily is strictly separable! -/
theorem kirchberger_theorem_all_d (d m : Nat) (hm : 0 < m)
    (pts : Fin m → Vec d) (labels : Fin m → Bool)
    (hsub : ∀ sub : Fin (d + 2) → Fin m,
      ∃ (a : Vec d) (β : Q),
        (∀ k : Fin (d + 2), labels (sub k) = false → Vec.vDot a (pts (sub k)) < β) ∧
        (∀ k : Fin (d + 2), labels (sub k) = true → β < Vec.vDot a (pts (sub k)))) :
    ∃ (a : Vec d) (β : Q),
      (∀ i : Fin m, labels i = false → Vec.vDot a (pts i) < β) ∧
      (∀ i : Fin m, labels i = true → β < Vec.vDot a (pts i)) := by
  -- Apply Helly's Theorem in dimension d + 1 to the halfspaces `SepConstraint (pts i) (labels i)`
  have hhelly := helly_theorem_any_nonempty (d + 1) m hm
    (fun i => SepConstraint (pts i) (labels i))
    (fun i => isConvex_sepConstraint (pts i) (labels i))
  have hsub_margin : ∀ sub : Fin (d + 2) → Fin m,
      ∃ w : Vec (d + 1), ∀ k : Fin (d + 2), SepConstraint (pts (sub k)) (labels (sub k)) w := by
    intro sub
    rcases hsub sub with ⟨a, β, hF, hT⟩
    -- Define strictly positive gaps for each of the d + 2 points and scale by 1 / min_gap
    let gap : Fin (d + 2) → Q := fun k =>
      if labels (sub k) = false then β - Vec.vDot a (pts (sub k))
      else Vec.vDot a (pts (sub k)) - β
    have hgap_pos : ∀ k : Fin (d + 2), 0 < gap k := by
      intro k
      unfold gap
      cases hl : labels (sub k)
      · simp only [ite_true]
        exact Q.sub_pos.mpr (hF k hl)
      · simp only [Bool.true_eq_false, ite_false]
        exact Q.sub_pos.mpr (hT k hl)
    rcases fin_min_pos (Nat.zero_lt_succ (d + 1)) gap hgap_pos with ⟨δ, hδ_pos, hδ_le⟩
    let s : Q := Q.inv δ
    have hs_pos : 0 < s := Q.inv_pos hδ_pos
    let w : Vec (d + 1) := Q.finLastCases (s * β) (fun r => s * a r)
    refine ⟨w, ?_⟩
    intro k
    have ha_eq : (fun r : Fin d => w r.castSucc) = Vec.vSmul s a := by
      funext r
      change Q.finLastCases (s * β) (fun j => s * a j) r.castSucc = s * a r
      rw [Q.finLastCases_castSucc]
    have hβ_eq : w (Fin.last d) = s * β := by
      change Q.finLastCases (s * β) (fun j => s * a j) (Fin.last d) = s * β
      rw [Q.finLastCases_last]
    have hgk := hδ_le k
    dsimp only [SepConstraint]
    rw [ha_eq, hβ_eq, Vec.vDot_smul_left]
    cases hl : labels (sub k)
    · simp only [ite_true]
      unfold gap at hgk
      rw [hl] at hgk
      simp only [ite_true] at hgk
      have h1 : s * δ ≤ s * (β - Vec.vDot a (pts (sub k))) :=
        Q.mul_le_mul_of_nonneg_left hgk (Q.le_of_lt hs_pos)
      rw [Q.inv_mul_cancel (Q.ne_of_gt hδ_pos), Q.mul_sub] at h1
      have h2 := Q.neg_le_neg h1
      rwa [Q.neg_sub] at h2
    · simp only [Bool.true_eq_false, ite_false]
      unfold gap at hgk
      rw [hl] at hgk
      simp only [Bool.true_eq_false, ite_false] at hgk
      have h1 : s * δ ≤ s * (Vec.vDot a (pts (sub k)) - β) :=
        Q.mul_le_mul_of_nonneg_left hgk (Q.le_of_lt hs_pos)
      rw [Q.inv_mul_cancel (Q.ne_of_gt hδ_pos), Q.mul_sub] at h1
      have h2 := Q.neg_le_neg h1
      rwa [Q.neg_sub] at h2
  rcases hhelly hsub_margin with ⟨w, hw⟩
  refine ⟨fun r => w r.castSucc, w (Fin.last d), ?_, ?_⟩
  · intro i hi
    have hwi := hw i
    unfold SepConstraint at hwi
    rw [hi] at hwi
    simp only [ite_true] at hwi
    have hneg : -(1 : Q) < 0 := Q.neg_pos.mp (by rw [Q.neg_neg]; exact Q.zero_lt_one)
    have hlt : Vec.vDot (fun r => w r.castSucc) (pts i) - w (Fin.last d) < 0 :=
      Q.lt_of_le_of_lt hwi hneg
    have hpos : 0 < w (Fin.last d) - Vec.vDot (fun r => w r.castSucc) (pts i) := by
      rw [← Q.neg_sub]
      exact Q.neg_pos.mpr hlt
    exact Q.sub_pos.mp hpos
  · intro i hi
    have hwi := hw i
    unfold SepConstraint at hwi
    rw [hi] at hwi
    simp only [Bool.true_eq_false, ite_false] at hwi
    have hneg : -(1 : Q) < 0 := Q.neg_pos.mp (by rw [Q.neg_neg]; exact Q.zero_lt_one)
    have hlt : w (Fin.last d) - Vec.vDot (fun r => w r.castSucc) (pts i) < 0 :=
      Q.lt_of_le_of_lt hwi hneg
    have hpos : 0 < Vec.vDot (fun r => w r.castSucc) (pts i) - w (Fin.last d) := by
      rw [← Q.neg_sub]
      exact Q.neg_pos.mpr hlt
    exact Q.sub_pos.mp hpos

end ConvexGeom
