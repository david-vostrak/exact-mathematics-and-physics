/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

import UniversalMatroid.Duality

/-!
# Pillar 5: Universal Linear / Representable Matroids, Uniform Matroids `U_{k,n}`, and Fano `F_7`

- Defines `DiscreteField F` (constructive field with `[DecidableEq F]` and explicit `inv`, zero choice).
- Implements a computable, choice-free Gaussian elimination kernel solver `gaussKernel` for ALL
  `m × k` matrices over ANY `[DiscreteField F]`, proving soundness (`gaussKernel_some`),
  completeness (`gaussKernel_none`), and existence of nontrivial kernels when `m < k`
  (`gaussKernel_isSome_of_lt`).
- Constructs `linearMatroid A : FinMatroid n` for EVERY `m × n` matrix `A` over EVERY
  `[DiscreteField F]`, proving exact equivalence `linear_matroid_valid` with column linear
  independence (`ColLinIndep A`).
- Constructs Uniform Matroids `uniformMatroid k n : FinMatroid n` with exact rank
  `min k (card A)` and exact duality `dualMatroid (uniformMatroid k n) = uniformMatroid (n - k) n`.
- Constructs the binary field `GF2` and the **Fano Matroid `F_7`** (`fanoMatroid : FinMatroid 7`),
  proving `rk = 3`, `rk* = 4`, `28` bases, and `7` size-3 circuit lines.

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

namespace UniversalMatroid

open FinSubset

/-! ## 1. Discrete Fields (Choice-Free, Init-Only) -/

/-- A constructive discrete field with decidable equality and explicit multiplicative inverse. -/
class DiscreteField (F : Type u) extends Zero F, One F, Add F, Mul F, Neg F where
  decEq : DecidableEq F
  inv : F → F
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  zero_add : ∀ a : F, 0 + a = a
  add_comm : ∀ a b : F, a + b = b + a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  one_mul : ∀ a : F, 1 * a = a
  mul_comm : ∀ a b : F, a * b = b * a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

instance [DiscreteField F] : DecidableEq F := DiscreteField.decEq

instance [DiscreteField F] : Sub F where
  sub a b := a + (-b)

namespace DiscreteField

variable {F : Type u} [DiscreteField F]

theorem add_zero (a : F) : a + 0 = a := by rw [add_comm, zero_add]
theorem neg_add_cancel (a : F) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem mul_one (a : F) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem sub_eq_add_neg (a b : F) : a - b = a + (-b) := rfl

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem neg_unique {a b : F} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel]

theorem neg_zero : -(0 : F) = 0 := (neg_unique (zero_add 0)).symm

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
    _ = 0 := zero_add 0

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  apply neg_unique; rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]

theorem inv_mul_cancel (a : F) (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem eq_neg_of_add_eq_zero {a b : F} (h : a + b = 0) : a = -b := by
  rw [add_comm] at h; exact neg_unique h

theorem solve_linear {a x s : F} (ha : a ≠ 0) (h : a * x + s = 0) : x = -(inv a * s) := by
  have h1 : a * x = -s := eq_neg_of_add_eq_zero h
  calc x = 1 * x := (one_mul x).symm
    _ = (inv a * a) * x := by rw [inv_mul_cancel a ha]
    _ = inv a * (a * x) := mul_assoc _ _ _
    _ = inv a * (-s) := by rw [h1]
    _ = -(inv a * s) := mul_neg _ _

end DiscreteField

/-! ## 2. Finite Sums over `Fin k` -/

/-- Sum `∑_{j : Fin k} f j` in a `DiscreteField`. -/
def sumFin {F : Type u} [DiscreteField F] : {k : Nat} → (Fin k → F) → F
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun j => f j.succ)

section SumFin

variable {F : Type u} [DiscreteField F]

theorem sumFin_zero (f : Fin 0 → F) : sumFin f = 0 := rfl

theorem sumFin_succ {k : Nat} (f : Fin (k + 1) → F) :
    sumFin f = f 0 + sumFin (fun j => f j.succ) := rfl

theorem sumFin_congr {k : Nat} {f g : Fin k → F} (h : ∀ j, f j = g j) :
    sumFin f = sumFin g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin_succ, h 0]
    congr 1
    exact ih (fun j => h j.succ)

theorem sumFin_eq_zero {k : Nat} {f : Fin k → F} (h : ∀ j, f j = 0) : sumFin f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumFin_succ, h 0, DiscreteField.zero_add]
    exact ih (fun j => h j.succ)

theorem sumFin_add {k : Nat} (f g : Fin k → F) :
    sumFin (fun j => f j + g j) = sumFin f + sumFin g := by
  induction k with
  | zero => exact (DiscreteField.zero_add 0).symm
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih]
    calc (f 0 + g 0) + (sumFin (fun j => f j.succ) + sumFin (fun j => g j.succ))
        = f 0 + (g 0 + (sumFin (fun j => f j.succ) + sumFin (fun j => g j.succ))) := DiscreteField.add_assoc _ _ _
      _ = f 0 + ((g 0 + sumFin (fun j => f j.succ)) + sumFin (fun j => g j.succ)) := by
            rw [DiscreteField.add_assoc (g 0) (sumFin (fun j => f j.succ)) (sumFin (fun j => g j.succ))]
      _ = f 0 + ((sumFin (fun j => f j.succ) + g 0) + sumFin (fun j => g j.succ)) := by rw [DiscreteField.add_comm (g 0)]
      _ = f 0 + (sumFin (fun j => f j.succ) + (g 0 + sumFin (fun j => g j.succ))) := by
            rw [DiscreteField.add_assoc (sumFin (fun j => f j.succ)) (g 0) (sumFin (fun j => g j.succ))]
      _ = (f 0 + sumFin (fun j => f j.succ)) + (g 0 + sumFin (fun j => g j.succ)) := (DiscreteField.add_assoc _ _ _).symm

theorem sumFin_neg {k : Nat} (f : Fin k → F) :
    sumFin (fun j => -f j) = -sumFin f := by
  induction k with
  | zero => exact DiscreteField.neg_zero.symm
  | succ k ih =>
    simp only [sumFin_succ, ih, DiscreteField.neg_add]

theorem sumFin_sub {k : Nat} (f g : Fin k → F) :
    sumFin (fun j => f j - g j) = sumFin f - sumFin g := by
  have h1 : (fun j => f j - g j) = (fun j => f j + (-g j)) := rfl
  rw [h1, sumFin_add, sumFin_neg]
  rfl

theorem sumFin_mul_left {k : Nat} (c : F) (f : Fin k → F) :
    sumFin (fun j => c * f j) = c * sumFin f := by
  induction k with
  | zero => exact (DiscreteField.mul_zero c).symm
  | succ k ih =>
    simp only [sumFin_succ, DiscreteField.left_distrib, ih]

theorem sumFin_mul_right {k : Nat} (f : Fin k → F) (c : F) :
    sumFin (fun j => f j * c) = sumFin f * c := by
  induction k with
  | zero => exact (DiscreteField.zero_mul c).symm
  | succ k ih =>
    simp only [sumFin_succ, DiscreteField.right_distrib, ih]

theorem sumFin_single {k : Nat} (j₀ : Fin k) (c : F) :
    sumFin (fun j : Fin k => if j = j₀ then c else 0) = c := by
  induction k with
  | zero => exact Fin.elim0 j₀
  | succ k ih =>
    rw [sumFin_succ]
    cases j₀ using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      have htail : sumFin (fun j : Fin k => if j.succ = (0 : Fin (k + 1)) then c else 0) = 0 := by
        apply sumFin_eq_zero
        intro j
        have hne : j.succ ≠ (0 : Fin (k + 1)) := fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h)
        simp [hne]
      rw [htail, DiscreteField.add_zero]
    | succ j₀' =>
      have hne0 : (0 : Fin (k + 1)) ≠ j₀'.succ := fun h => Nat.succ_ne_zero j₀'.val (congrArg Fin.val h).symm
      simp only [hne0, ↓reduceIte, DiscreteField.zero_add]
      have htail : (fun j : Fin k => if j.succ = j₀'.succ then c else 0) =
                   (fun j : Fin k => if j = j₀' then c else 0) := by
        funext j
        by_cases h : j = j₀'
        · subst h; simp
        · have h' : j.succ ≠ j₀'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, h']
      rw [htail]
      exact ih j₀'

theorem sumFin_succAbove {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → F) :
    sumFin f = f p + sumFin (fun j : Fin k => f (finSuccAbove p j)) := by
  induction k with
  | zero =>
    have hp : p = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.isLt))
    subst hp
    simp [sumFin_succ, sumFin_zero]
  | succ k ih =>
    cases p using Fin.cases with
    | zero =>
      rw [sumFin_succ]
      congr 1
    | succ p' =>
      rw [sumFin_succ, ih p' (fun j => f j.succ)]
      have h0_above : finSuccAbove p'.succ (0 : Fin (k + 1)) = (0 : Fin (k + 2)) := by
        have hlt : (0 : Fin (k + 1)).val < p'.succ.val := Nat.zero_lt_succ p'.val
        simp only [finSuccAbove, hlt, ↓reduceDIte]
        rfl
      have hsucc_above : ∀ j : Fin k, finSuccAbove p'.succ j.succ = (finSuccAbove p' j).succ := by
        intro j
        by_cases h : j.val < p'.val
        · apply Fin.ext; simp [finSuccAbove, h]
        · apply Fin.ext; simp [finSuccAbove, h]
      rw [sumFin_succ (fun j : Fin (k + 1) => f (finSuccAbove p'.succ j)), h0_above]
      have htail : sumFin (fun j : Fin k => f (finSuccAbove p'.succ j.succ)) =
                   sumFin (fun j : Fin k => f (finSuccAbove p' j).succ) := by
        apply sumFin_congr; intro j; rw [hsucc_above j]
      rw [htail]
      calc f 0 + (f p'.succ + sumFin (fun j : Fin k => f (finSuccAbove p' j).succ))
          = (f 0 + f p'.succ) + sumFin (fun j : Fin k => f (finSuccAbove p' j).succ) := (DiscreteField.add_assoc _ _ _).symm
        _ = (f p'.succ + f 0) + sumFin (fun j : Fin k => f (finSuccAbove p' j).succ) := by rw [DiscreteField.add_comm (f 0)]
        _ = f p'.succ + (f 0 + sumFin (fun j : Fin k => f (finSuccAbove p' j).succ)) := DiscreteField.add_assoc _ _ _

theorem sumFin_comm {a b : Nat} (f : Fin a → Fin b → F) :
    sumFin (fun i : Fin a => sumFin (fun j : Fin b => f i j)) =
    sumFin (fun j : Fin b => sumFin (fun i : Fin a => f i j)) := by
  induction a with
  | zero =>
    rw [sumFin_zero]
    symm
    exact sumFin_eq_zero (fun _ => rfl)
  | succ a ih =>
    rw [sumFin_succ, ih (fun i j => f i.succ j), ← sumFin_add]
    apply sumFin_congr
    intro j
    rw [sumFin_succ]

end SumFin

/-! ## 3. Computable Choice-Free Gaussian Elimination Kernel Solver -/

section GaussElim

variable {F : Type u} [DiscreteField F]

/-- Search `finList k` for the first column index with a nonzero entry in row `r`. -/
def findPivot {k : Nat} (r : Fin k → F) : Option (Fin k) :=
  (finList k).find? (fun j => decide (r j ≠ 0))

theorem findPivot_some {k : Nat} {r : Fin k → F} {p : Fin k} (h : findPivot r = some p) :
    r p ≠ 0 := by
  unfold findPivot at h
  have h1 := List.find?_some h
  exact decide_eq_true_eq.mp h1

theorem findPivot_none {k : Nat} {r : Fin k → F} (h : findPivot r = none) :
    ∀ j : Fin k, r j = 0 := by
  intro j
  unfold findPivot at h
  have h1 := List.find?_eq_none.mp h j (mem_finList j)
  if hj : r j = 0 then exact hj
  else
    have ht : decide (r j ≠ 0) = true := decide_eq_true_eq.mpr hj
    exact absurd ht h1

/-- Lift a kernel vector `v' : Fin k' → F` and pivot coordinate `vp : F` to `Fin (k' + 1) → F`. -/
def liftPivotVec {k' : Nat} (p : Fin (k' + 1)) (vp : F) (v' : Fin k' → F) : Fin (k' + 1) → F :=
  fun q =>
    if hq : q = p then vp
    else if hlt : q.val < p.val then
      v' ⟨q.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩
    else
      v' ⟨q.val - 1, by
        have hne : q.val ≠ p.val := fun h => hq (Fin.ext h)
        omega⟩

omit [DiscreteField F] in
theorem liftPivotVec_pivot {k' : Nat} (p : Fin (k' + 1)) (vp : F) (v' : Fin k' → F) :
    liftPivotVec p vp v' p = vp := by
  simp [liftPivotVec]

omit [DiscreteField F] in
theorem liftPivotVec_succAbove {k' : Nat} (p : Fin (k' + 1)) (vp : F) (v' : Fin k' → F)
    (j : Fin k') :
    liftPivotVec p vp v' (finSuccAbove p j) = v' j := by
  have hne : finSuccAbove p j ≠ p := finSuccAbove_ne p j
  simp only [liftPivotVec, hne, ↓reduceDIte]
  unfold finSuccAbove
  split
  · simp
  · next hge =>
    have hnot : ¬ (j.val + 1 < p.val) := fun h => hge (Nat.lt_of_succ_lt h)
    simp only [hnot, ↓reduceDIte]
    congr 1

/-- Computable choice-free Gaussian elimination kernel solver:
returns `some v` with `v ≠ 0` and `M v = 0` iff `ker M ≠ {0}`, and `none` iff `ker M = {0}`. -/
def gaussKernel : {m k : Nat} → (Fin m → Fin k → F) → Option (Fin k → F)
  | 0, 0, _ => none
  | 0, k' + 1, _ => some (fun j => if j = ⟨0, Nat.zero_lt_succ k'⟩ then 1 else 0)
  | _ + 1, k, M =>
    match findPivot (M 0) with
    | none => gaussKernel (fun i j => M i.succ j)
    | some p =>
      match k, p, M with
      | 0, p, _ => Fin.elim0 p
      | _ + 1, p, M =>
        let invP : F := DiscreteField.inv (M 0 p)
        let M' := fun i j =>
          M i.succ (finSuccAbove p j) - M i.succ p * invP * M 0 (finSuccAbove p j)
        match gaussKernel M' with
        | none => none
        | some v' =>
          let vp : F := -(invP * sumFin (fun j => M 0 (finSuccAbove p j) * v' j))
          some (liftPivotVec p vp v')

/-- Soundness of `gaussKernel`: any returned vector is nonzero and lies in `ker M`. -/
theorem gaussKernel_some :
    ∀ {m k : Nat} (M : Fin m → Fin k → F) (v : Fin k → F),
      gaussKernel M = some v →
      (∃ j : Fin k, v j ≠ 0) ∧ ∀ i : Fin m, sumFin (fun j : Fin k => M i j * v j) = 0
  | 0, 0, _, _, h => by simp [gaussKernel] at h
  | 0, k' + 1, _, v, h => by
    simp only [gaussKernel, Option.some.injEq] at h
    subst h
    refine ⟨⟨⟨0, Nat.zero_lt_succ k'⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [↓reduceIte]
    exact fun h1 => DiscreteField.zero_ne_one h1.symm
  | m' + 1, k, M, v, h => by
    unfold gaussKernel at h
    cases hp : findPivot (M 0) with
    | none =>
      rw [hp] at h
      have hrow0 := findPivot_none hp
      obtain ⟨hne, hker⟩ := gaussKernel_some (fun i j => M i.succ j) v h
      refine ⟨hne, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        apply sumFin_eq_zero
        intro j
        rw [hrow0 j, DiscreteField.zero_mul]
      | succ i' => exact hker i'
    | some p =>
      rw [hp] at h
      have hp_ne : M 0 p ≠ 0 := findPivot_some hp
      cases k with
      | zero => exact Fin.elim0 p
      | succ k' =>
        simp only at h
        let invP : F := DiscreteField.inv (M 0 p)
        let M' : Fin m' → Fin k' → F :=
          fun i j => M i.succ (finSuccAbove p j) - M i.succ p * invP * M 0 (finSuccAbove p j)
        cases hrec : gaussKernel M' with
        | none => rw [hrec] at h; simp at h
        | some v' =>
          rw [hrec] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨⟨j0, hj0⟩, hv'_ker⟩ := gaussKernel_some M' v' hrec
          let vp : F := -(invP * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j))
          refine ⟨⟨finSuccAbove p j0, ?_⟩, ?_⟩
          · rw [liftPivotVec_succAbove]; exact hj0
          · intro i
            rw [sumFin_succAbove p, liftPivotVec_pivot]
            have htail : sumFin (fun j : Fin k' => M i (finSuccAbove p j) * liftPivotVec p vp v' (finSuccAbove p j)) =
                         sumFin (fun j : Fin k' => M i (finSuccAbove p j) * v' j) :=
              sumFin_congr (fun j => by rw [liftPivotVec_succAbove])
            rw [htail]
            cases i using Fin.cases with
            | zero =>
              change M 0 p * -(invP * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j)) +
                     sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j) = 0
              dsimp only [invP]
              rw [DiscreteField.mul_neg, ← DiscreteField.mul_assoc,
                  DiscreteField.mul_inv_cancel (M 0 p) hp_ne, DiscreteField.one_mul,
                  DiscreteField.neg_add_cancel]
            | succ i' =>
              have hker := hv'_ker i'
              have hexp :
                  sumFin (fun j : Fin k' => M' i' j * v' j) =
                  sumFin (fun j : Fin k' => M i'.succ (finSuccAbove p j) * v' j) -
                  (M i'.succ p * invP) * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j) := by
                have hfun : (fun j : Fin k' => M' i' j * v' j) =
                            (fun j : Fin k' => M i'.succ (finSuccAbove p j) * v' j -
                              (M i'.succ p * invP) * (M 0 (finSuccAbove p j) * v' j)) := by
                  funext j
                  simp only [M', DiscreteField.sub_mul, DiscreteField.mul_assoc]
                rw [hfun, sumFin_sub, sumFin_mul_left]
              rw [hexp] at hker
              have hterm : M i'.succ p * vp =
                  -((M i'.succ p * invP) * sumFin (fun j : Fin k' => M 0 (finSuccAbove p j) * v' j)) := by
                dsimp only [vp]; rw [DiscreteField.mul_neg, DiscreteField.mul_assoc]
              rw [hterm, DiscreteField.add_comm]
              exact hker

/-- Completeness of `gaussKernel`: returning `none` guarantees `ker M = {0}`. -/
theorem gaussKernel_none :
    ∀ {m k : Nat} (M : Fin m → Fin k → F),
      gaussKernel M = none →
      ∀ v : Fin k → F, (∀ i : Fin m, sumFin (fun j : Fin k => M i j * v j) = 0) →
        ∀ j : Fin k, v j = 0
  | 0, 0, _, _, _, _, j => Fin.elim0 j
  | 0, _ + 1, _, h, _, _, _ => by simp [gaussKernel] at h
  | m' + 1, k, M, h, v, hker, j => by
    unfold gaussKernel at h
    cases hp : findPivot (M 0) with
    | none =>
      rw [hp] at h
      exact gaussKernel_none (fun i q => M i.succ q) h v (fun i => hker i.succ) j
    | some p =>
      rw [hp] at h
      have hp_ne : M 0 p ≠ 0 := findPivot_some hp
      cases k with
      | zero => exact Fin.elim0 p
      | succ k' =>
        simp only at h
        let invP : F := DiscreteField.inv (M 0 p)
        let M' : Fin m' → Fin k' → F :=
          fun i q => M i.succ (finSuccAbove p q) - M i.succ p * invP * M 0 (finSuccAbove p q)
        cases hrec : gaussKernel M' with
        | some _ => rw [hrec] at h; simp at h
        | none =>
          -- From row 0: M 0 p * v p + ∑ M 0 (finSuccAbove p q) * v (finSuccAbove p q) = 0!
          let v' : Fin k' → F := fun q => v (finSuccAbove p q)
          have hrow0 : M 0 p * v p + sumFin (fun q : Fin k' => M 0 (finSuccAbove p q) * v' q) = 0 := by
            have h0 := hker 0
            rw [sumFin_succAbove p] at h0
            exact h0
          have hvp : v p = -(invP * sumFin (fun q : Fin k' => M 0 (finSuccAbove p q) * v' q)) :=
            DiscreteField.solve_linear hp_ne hrow0
          have hv'_ker : ∀ i : Fin m', sumFin (fun q : Fin k' => M' i q * v' q) = 0 := by
            intro i
            have hi := hker i.succ
            rw [sumFin_succAbove p] at hi
            have hexp :
                sumFin (fun q : Fin k' => M' i q * v' q) =
                sumFin (fun q : Fin k' => M i.succ (finSuccAbove p q) * v' q) -
                (M i.succ p * invP) * sumFin (fun q : Fin k' => M 0 (finSuccAbove p q) * v' q) := by
              have hfun : (fun q : Fin k' => M' i q * v' q) =
                          (fun q : Fin k' => M i.succ (finSuccAbove p q) * v' q -
                            (M i.succ p * invP) * (M 0 (finSuccAbove p q) * v' q)) := by
                funext q; simp only [M', DiscreteField.sub_mul, DiscreteField.mul_assoc]
              rw [hfun, sumFin_sub, sumFin_mul_left]
            rw [hexp]
            have hterm : M i.succ p * v p =
                -((M i.succ p * invP) * sumFin (fun q : Fin k' => M 0 (finSuccAbove p q) * v' q)) := by
              rw [hvp, DiscreteField.mul_neg, DiscreteField.mul_assoc]
            rw [hterm, DiscreteField.add_comm] at hi
            exact hi
          have hv'_zero : ∀ q : Fin k', v' q = 0 := gaussKernel_none M' hrec v' hv'_ker
          by_cases hjp : j = p
          · rw [hjp, hvp]
            have hs0 : sumFin (fun q : Fin k' => M 0 (finSuccAbove p q) * v' q) = 0 :=
              sumFin_eq_zero (fun q => by rw [hv'_zero q, DiscreteField.mul_zero])
            rw [hs0, DiscreteField.mul_zero, DiscreteField.neg_zero]
          · -- j ≠ p, so j = finSuccAbove p q for an explicit q : Fin k'!
            if hlt : j.val < p.val then
              let q : Fin k' := ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩
              have hjeq : finSuccAbove p q = j := by
                apply Fin.ext; simp [finSuccAbove, q, hlt]
              rw [← hjeq]; exact hv'_zero q
            else
              have hne : j.val ≠ p.val := fun hv => hjp (Fin.ext hv)
              let q : Fin k' := ⟨j.val - 1, by omega⟩
              have hnot : ¬ (q.val < p.val) := by dsimp only [q]; omega
              have hjeq : finSuccAbove p q = j := by
                apply Fin.ext; simp [finSuccAbove, q, hnot]; omega
              rw [← hjeq]; exact hv'_zero q

/-- Underdetermined linear systems (`m < k`) ALWAYS have a constructive nonzero kernel vector. -/
theorem gaussKernel_isSome_of_lt :
    ∀ {m k : Nat} (_hlt : m < k) (M : Fin m → Fin k → F),
      ∃ v : Fin k → F, gaussKernel M = some v
  | 0, 0, hlt, _ => absurd hlt (Nat.not_lt_zero 0)
  | 0, k' + 1, _, _ => ⟨fun j => if j = ⟨0, Nat.zero_lt_succ k'⟩ then 1 else 0, rfl⟩
  | m' + 1, k, hlt, M => by
    unfold gaussKernel
    cases hp : findPivot (M 0) with
    | none => exact gaussKernel_isSome_of_lt (Nat.lt_of_succ_lt hlt) (fun i j => M i.succ j)
    | some p =>
      cases k with
      | zero => exact Fin.elim0 p
      | succ k' =>
        simp only
        let invP : F := DiscreteField.inv (M 0 p)
        let M' : Fin m' → Fin k' → F :=
          fun i j => M i.succ (finSuccAbove p j) - M i.succ p * invP * M 0 (finSuccAbove p j)
        obtain ⟨v', hv'⟩ := gaussKernel_isSome_of_lt (Nat.lt_of_succ_lt_succ hlt) M'
        rw [hv']
        exact ⟨_, rfl⟩

end GaussElim

/-! ## 4. Universal Linear / Representable Matroids over Arbitrary `[DiscreteField F]` -/

section LinearMatroid

variable {F : Type u} [DiscreteField F]

/-- Linear independence of the columns indexed by `I : FinSubset n` in matrix `A : Fin m → Fin n → F`. -/
def ColLinIndep {m n : Nat} (A : Fin m → Fin n → F) (I : FinSubset n) : Prop :=
  ∀ c : Fin n → F,
    (∀ j : Fin n, I.mem j = false → c j = 0) →
    (∀ r : Fin m, sumFin (fun j : Fin n => A r j * c j) = 0) →
    ∀ j : Fin n, c j = 0

/-- Canonical ordered list of columns belonging to `I`. -/
def colList {n : Nat} (I : FinSubset n) : List (Fin n) :=
  (finList n).filter I.mem

theorem colList_nodup {n : Nat} (I : FinSubset n) : (colList I).Nodup :=
  (finList_nodup n).filter I.mem

theorem mem_colList_iff {n : Nat} (I : FinSubset n) (x : Fin n) :
    x ∈ colList I ↔ I.mem x = true := by
  simp [colList, mem_finList x]

theorem colList_length {n : Nat} (I : FinSubset n) : (colList I).length = card I := by
  unfold colList card
  rw [List.countP_eq_length_filter]

/-- Restriction of `A` to the columns in `I`. -/
def subMatrix {m n : Nat} (A : Fin m → Fin n → F) (I : FinSubset n) :
    Fin m → Fin (colList I).length → F :=
  fun r j => A r (colList I)[j]

/-- Computable Boolean oracle for column linear independence over any `[DiscreteField F]`. -/
def colLinIndepBool {m n : Nat} (A : Fin m → Fin n → F) (I : FinSubset n) : Bool :=
  (gaussKernel (subMatrix A I)).isNone

/-- Helper: relating `sumFin` over `Fin n` (for `c` supported on `l`) to `sumFin` over `Fin l.length`. -/
private theorem sumFin_eq_sumFin_colList {n : Nat} (g : Fin n → F) (I : FinSubset n)
    (hsupp : ∀ j : Fin n, I.mem j = false → g j = 0) :
    sumFin g = sumFin (fun idx : Fin (colList I).length => g (colList I)[idx]) := by
  -- Prove general list-sum equality: sumFin g = listSum (finList n) = listSum (colList I) = sumFin over colList!
  let lsum : List (Fin n) → F := List.foldr (fun x acc => g x + acc) 0
  have hlsum_fin : ∀ {k : Nat} (f : Fin k → F),
      sumFin f = List.foldr (fun x acc => f x + acc) 0 (finList k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f
      simp only [finList, List.foldr_cons, sumFin_succ]
      congr 1
      rw [ih (fun j => f j.succ)]
      have hmap : ∀ (l : List (Fin k)),
          List.foldr (fun x acc => f x + acc) 0 (l.map Fin.succ) =
          List.foldr (fun x acc => f x.succ + acc) 0 l := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihl => simp [List.map_cons, ihl]
      exact (hmap (finList k)).symm
  have hlsum_filter : ∀ (l : List (Fin n)),
      List.foldr (fun x acc => g x + acc) 0 l =
      List.foldr (fun x acc => g x + acc) 0 (l.filter I.mem) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, List.filter_cons]
      cases hx : I.mem x with
      | true => simp only [↓reduceIte, List.foldr_cons, ih]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hsupp x hx, DiscreteField.zero_add]
        exact ih
  have hlsum_idx : ∀ (l : List (Fin n)),
      List.foldr (fun x acc => g x + acc) 0 l =
      sumFin (fun idx : Fin l.length => g l[idx]) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, sumFin_succ]
      congr 1
  rw [hlsum_fin g, hlsum_filter (finList n)]
  exact hlsum_idx (colList I)

/-- Exact equivalence between computable `colLinIndepBool` and mathematical `ColLinIndep`. -/
theorem colLinIndepBool_eq_true_iff {m n : Nat} (A : Fin m → Fin n → F) (I : FinSubset n) :
    colLinIndepBool A I = true ↔ ColLinIndep A I := by
  unfold colLinIndepBool ColLinIndep
  cases hk : gaussKernel (subMatrix A I) with
  | none =>
    simp only [Option.isNone_none, true_iff]
    intro c hsupp hker j
    cases hjI : I.mem j with
    | false => exact hsupp j hjI
    | true =>
      let v : Fin (colList I).length → F := fun idx => c (colList I)[idx]
      have hv_ker : ∀ r : Fin m, sumFin (fun idx => subMatrix A I r idx * v idx) = 0 := by
        intro r
        have hr := hker r
        have hsupp_r : ∀ q : Fin n, I.mem q = false → A r q * c q = 0 := by
          intro q hq; rw [hsupp q hq, DiscreteField.mul_zero]
        rw [sumFin_eq_sumFin_colList (fun q => A r q * c q) I hsupp_r] at hr
        exact hr
      have hv0 := gaussKernel_none (subMatrix A I) hk v hv_ker
      have hj_mem : j ∈ colList I := (mem_colList_iff I j).mpr hjI
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj_mem
      have hval := hv0 ⟨idx, hidx_lt⟩
      change c (colList I)[idx] = 0 at hval
      rw [hidx_eq] at hval
      exact hval
  | some v =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
    obtain ⟨⟨idx0, hidx0⟩, hv_ker⟩ := gaussKernel_some (subMatrix A I) v hk
    intro hlin
    -- Lift v to c : Fin n → F supported on colList I!
    let c : Fin n → F := fun j =>
      if h : (colList I).idxOf j < (colList I).length then v ⟨(colList I).idxOf j, h⟩ else 0
    have hc_get : ∀ idx : Fin (colList I).length, c (colList I)[idx] = v idx := by
      intro idx
      have hidx : (colList I).idxOf (colList I)[idx] = idx.val :=
        List.Nodup.idxOf_getElem (colList_nodup I) idx.val idx.isLt
      change (if h : (colList I).idxOf (colList I)[idx] < (colList I).length then
        v ⟨(colList I).idxOf (colList I)[idx], h⟩ else 0) = v idx
      simp only [hidx, idx.isLt, ↓reduceDIte]
    have hc_supp : ∀ j : Fin n, I.mem j = false → c j = 0 := by
      intro j hj
      have hnot : j ∉ colList I := fun hm => by
        have ht := (mem_colList_iff I j).mp hm; rw [hj] at ht; exact absurd ht (by decide)
      have hge : ¬ ((colList I).idxOf j < (colList I).length) := by
        intro hlt; exact hnot (mem_of_idxOf_lt_length j hlt)
      simp only [c, hge, ↓reduceDIte]
    have hc_ker : ∀ r : Fin m, sumFin (fun j : Fin n => A r j * c j) = 0 := by
      intro r
      have hsupp_r : ∀ q : Fin n, I.mem q = false → A r q * c q = 0 := by
        intro q hq; rw [hc_supp q hq, DiscreteField.mul_zero]
      rw [sumFin_eq_sumFin_colList (fun q => A r q * c q) I hsupp_r]
      have hcongr : sumFin (fun idx : Fin (colList I).length => A r (colList I)[idx] * c (colList I)[idx]) =
                    sumFin (fun idx : Fin (colList I).length => subMatrix A I r idx * v idx) :=
        sumFin_congr (fun idx => by simp only [subMatrix, hc_get idx])
      rw [hcongr]
      exact hv_ker r
    have hc0 := hlin c hc_supp hc_ker (colList I)[idx0]
    rw [hc_get idx0] at hc0
    exact hidx0 hc0

/-- Augmented matrix placing column `e` at index `0` followed by `colList I`. -/
private def augMatrix {m n : Nat} (A : Fin m → Fin n → F) (I : FinSubset n) (e : Fin n) :
    Fin m → Fin ((colList I).length + 1) → F :=
  fun r j => Fin.cases (A r e) (fun idx => A r (colList I)[idx]) j

/-- **THEOREM 5A (Universal Linear / Representable Matroid):**
For EVERY `[DiscreteField F]` and EVERY `m × n` matrix `A : Fin m → Fin n → F`, the linearly
independent column subsets of `A` form a valid finite matroid `linearMatroid A : FinMatroid n`. -/
def linearMatroid {m n : Nat} (A : Fin m → Fin n → F) : FinMatroid n where
  indep := colLinIndepBool A
  indep_empty := by
    rw [colLinIndepBool_eq_true_iff]
    intro c hsupp _ j
    exact hsupp j (mem_empty j)
  indep_hereditary := by
    intro I J hJ hIJ
    rw [colLinIndepBool_eq_true_iff] at hJ ⊢
    intro c hsupp hker j
    apply hJ c _ hker j
    intro q hqJ
    apply hsupp q
    cases hqI : I.mem q with
    | false => rfl
    | true => have := hIJ q hqI; rw [hqJ] at this; exact absurd this (by decide)
  indep_augment := by
    intro I J hI hJ hlt
    rw [colLinIndepBool_eq_true_iff] at hI hJ
    if hex : ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ colLinIndepBool A (insert e I) = true then
      exact hex
    else
      -- Every column j ∈ J is constructively in the span of I via `gaussKernel`!
      exfalso
      -- Build the explicit |I| × |J| coordinate matrix B directly (ZERO Classical.choice!):
      let coeffFn : Fin n → Fin (colList I).length → F := fun e =>
        if h : I.mem e = true then
          fun idx => if (colList I)[idx] = e then 1 else 0
        else
          match gaussKernel (augMatrix A I e) with
          | none => fun _ => 0
          | some u => fun idx => -(DiscreteField.inv (u 0) * u idx.succ)
      -- Verify coeffFn e actually expresses column e for EVERY e ∈ J!
      have hcoeff_spec : ∀ e : Fin n, J.mem e = true →
          ∀ r : Fin m, A r e = sumFin (fun idx : Fin (colList I).length => A r (colList I)[idx] * coeffFn e idx) := by
        intro e heJ r
        dsimp only [coeffFn]
        split
        · next heI =>
          obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := List.getElem_of_mem ((mem_colList_iff I e).mpr heI)
          let k0 : Fin (colList I).length := ⟨idx0, hidx0_lt⟩
          have hfun : (fun idx : Fin (colList I).length => A r (colList I)[idx] * (if (colList I)[idx] = e then 1 else 0)) =
                      (fun idx : Fin (colList I).length => if idx = k0 then A r e else 0) := by
            funext idx
            by_cases h : idx = k0
            · subst h
              have hk0_eq : (colList I)[k0] = e := hidx0_eq
              rw [hk0_eq]; simp [DiscreteField.mul_one]
            · have hne : (colList I)[idx] ≠ e := by
                intro heq
                have hsame : (colList I)[idx] = (colList I)[k0] := heq.trans hidx0_eq.symm
                have hval : idx.val = k0.val := by
                  have hnd := colList_nodup I
                  have h1 : (colList I).idxOf (colList I)[idx] = idx.val := List.Nodup.idxOf_getElem hnd idx.val idx.isLt
                  have h2 : (colList I).idxOf (colList I)[k0] = k0.val := List.Nodup.idxOf_getElem hnd k0.val k0.isLt
                  rw [hsame] at h1; omega
                exact h (Fin.ext hval)
              simp only [h, hne, ↓reduceIte, DiscreteField.mul_zero]
          rw [hfun, sumFin_single k0 (A r e)]
        · next heI_not =>
          have heI : I.mem e = false := by cases h : I.mem e <;> simp_all
          have hnot_ind : ¬ ColLinIndep A (insert e I) := by
            intro hind
            have hb := (colLinIndepBool_eq_true_iff A (insert e I)).mpr hind
            exact hex ⟨e, heJ, heI, hb⟩
          cases haug : gaussKernel (augMatrix A I e) with
          | none =>
            exfalso
            -- Re-use exists_col_comb_of_dep? Even cleaner: show haug = none contradicts hnot_ind directly!
            apply hnot_ind
            intro c hsupp hker j
            cases hj : (insert e I).mem j with
            | false => exact hsupp j hj
            | true =>
              let u : Fin ((colList I).length + 1) → F :=
                Fin.cases (c e) (fun idx => c (colList I)[idx])
              have hu_ker : ∀ r' : Fin m, sumFin (fun k => augMatrix A I e r' k * u k) = 0 := by
                intro r'
                rw [sumFin_succ]
                let f : Fin n → F := fun q => if q = e then 0 else A r' q * c q
                have hf_supp : ∀ q : Fin n, I.mem q = false → f q = 0 := by
                  intro q hq
                  by_cases hqe : q = e
                  · simp [f, hqe]
                  · simp only [f, hqe, ↓reduceIte]
                    have hnot_ins : (insert e I).mem q = false := by rw [mem_insert_of_ne hqe I]; exact hq
                    rw [hsupp q hnot_ins, DiscreteField.mul_zero]
                have hsplit : sumFin (fun q : Fin n => A r' q * c q) = A r' e * c e + sumFin f := by
                  have hfun : (fun q : Fin n => A r' q * c q) =
                              (fun q : Fin n => (if q = e then A r' e * c e else 0) + f q) := by
                    funext q
                    by_cases hqe : q = e
                    · subst hqe; simp [f, DiscreteField.add_zero]
                    · simp [f, hqe, DiscreteField.zero_add]
                  rw [hfun, sumFin_add, sumFin_single e (A r' e * c e)]
                have hf_eq : sumFin (fun idx : Fin (colList I).length => A r' (colList I)[idx] * c (colList I)[idx]) =
                             sumFin f := by
                  rw [sumFin_eq_sumFin_colList f I hf_supp]
                  apply sumFin_congr
                  intro idx
                  have hne : (colList I)[idx.val] ≠ e := by
                    intro heq
                    have ht := (mem_colList_iff I e).mp (heq ▸ List.getElem_mem idx.isLt)
                    rw [heI] at ht; exact absurd ht (by decide)
                  change A r' (colList I)[idx.val] * c (colList I)[idx.val] =
                         if (colList I)[idx.val] = e then 0 else A r' (colList I)[idx.val] * c (colList I)[idx.val]
                  simp [hne]
                have htail : sumFin (fun idx : Fin (colList I).length => augMatrix A I e r' idx.succ * u idx.succ) =
                             sumFin (fun idx : Fin (colList I).length => A r' (colList I)[idx] * c (colList I)[idx]) :=
                  sumFin_congr (fun _ => rfl)
                rw [htail, hf_eq]
                change A r' e * c e + sumFin f = 0
                rw [← hsplit]; exact hker r'
              have hu0 := gaussKernel_none (augMatrix A I e) haug u hu_ker
              rcases (mem_insert_iff e I j).mp hj with rfl | hjI
              · exact hu0 0
              · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((mem_colList_iff I j).mpr hjI)
                have := hu0 (Fin.succ ⟨idx, hidx_lt⟩)
                simpa [u, hidx_eq] using this
          | some u =>
            obtain ⟨⟨k0, hk0⟩, hu_ker⟩ := gaussKernel_some (augMatrix A I e) u haug
            have hu0_ne : u 0 ≠ 0 := by
              intro hu0_eq
              have hex_tail : ∃ idx : Fin (colList I).length, u idx.succ ≠ 0 := by
                cases k0 using Fin.cases with
                | zero => exact absurd hu0_eq hk0
                | succ idx => exact ⟨idx, hk0⟩
              let c : Fin n → F := fun j =>
                if h : (colList I).idxOf j < (colList I).length then u (Fin.succ ⟨(colList I).idxOf j, h⟩) else 0
              have hc_get : ∀ idx : Fin (colList I).length, c (colList I)[idx] = u idx.succ := by
                intro idx
                have hidx : (colList I).idxOf (colList I)[idx] = idx.val :=
                  List.Nodup.idxOf_getElem (colList_nodup I) idx.val idx.isLt
                change (if h : (colList I).idxOf (colList I)[idx] < (colList I).length then
                  u (Fin.succ ⟨(colList I).idxOf (colList I)[idx], h⟩) else 0) = u idx.succ
                simp only [hidx, idx.isLt, ↓reduceDIte]
              have hc_supp : ∀ j : Fin n, I.mem j = false → c j = 0 := by
                intro j hj
                have hnot : j ∉ colList I := fun hm => by
                  have ht := (mem_colList_iff I j).mp hm; rw [hj] at ht; exact absurd ht (by decide)
                have hge : ¬ ((colList I).idxOf j < (colList I).length) := fun hlt => hnot (mem_of_idxOf_lt_length j hlt)
                simp only [c, hge, ↓reduceDIte]
              have hc_ker : ∀ r' : Fin m, sumFin (fun j : Fin n => A r' j * c j) = 0 := by
                intro r'
                have hsupp_r : ∀ q : Fin n, I.mem q = false → A r' q * c q = 0 := by
                  intro q hq; rw [hc_supp q hq, DiscreteField.mul_zero]
                rw [sumFin_eq_sumFin_colList (fun q => A r' q * c q) I hsupp_r]
                have hr := hu_ker r'
                rw [sumFin_succ] at hr
                have h0 : augMatrix A I e r' 0 * u 0 = 0 := by rw [hu0_eq, DiscreteField.mul_zero]
                rw [h0, DiscreteField.zero_add] at hr
                have hcongr : sumFin (fun idx : Fin (colList I).length => A r' (colList I)[idx] * c (colList I)[idx]) =
                              sumFin (fun idx : Fin (colList I).length => augMatrix A I e r' idx.succ * u idx.succ) :=
                  sumFin_congr (fun idx => by simp only [augMatrix, Fin.cases_succ, hc_get idx])
                rw [hcongr]; exact hr
              obtain ⟨idx, hidx_ne⟩ := hex_tail
              have hc0 := hI c hc_supp hc_ker (colList I)[idx]
              rw [hc_get idx] at hc0
              exact hidx_ne hc0
            have hr := hu_ker r
            rw [sumFin_succ] at hr
            have h0 : augMatrix A I e r 0 * u 0 = u 0 * A r e := DiscreteField.mul_comm _ _
            rw [h0] at hr
            have hsolve := DiscreteField.solve_linear hu0_ne hr
            rw [hsolve, ← DiscreteField.mul_neg, ← sumFin_neg, ← sumFin_mul_left]
            apply sumFin_congr
            intro idx
            simp only [augMatrix, Fin.cases_succ, DiscreteField.mul_neg]
            congr 1
            calc DiscreteField.inv (u 0) * (A r (colList I)[idx] * u idx.succ)
                = (DiscreteField.inv (u 0) * A r (colList I)[idx]) * u idx.succ := (DiscreteField.mul_assoc _ _ _).symm
              _ = (A r (colList I)[idx] * DiscreteField.inv (u 0)) * u idx.succ := by rw [DiscreteField.mul_comm (DiscreteField.inv (u 0))]
              _ = A r (colList I)[idx] * (DiscreteField.inv (u 0) * u idx.succ) := DiscreteField.mul_assoc _ _ _
      -- Apply gaussKernel_isSome_of_lt to the |I| × |J| matrix B!
      let B : Fin (colList I).length → Fin (colList J).length → F :=
        fun iIdx jIdx => coeffFn (colList J)[jIdx] iIdx
      have hlen_lt : (colList I).length < (colList J).length := by
        rw [colList_length I, colList_length J]; exact hlt
      obtain ⟨v, hv_some⟩ := gaussKernel_isSome_of_lt hlen_lt B
      obtain ⟨⟨j0, hj0⟩, hv_ker⟩ := gaussKernel_some B v hv_some
      -- Lift v to a nonzero linear dependence among columns of J!
      let c : Fin n → F := fun j =>
        if h : (colList J).idxOf j < (colList J).length then v ⟨(colList J).idxOf j, h⟩ else 0
      have hc_get : ∀ jIdx : Fin (colList J).length, c (colList J)[jIdx] = v jIdx := by
        intro jIdx
        have hidx : (colList J).idxOf (colList J)[jIdx] = jIdx.val :=
          List.Nodup.idxOf_getElem (colList_nodup J) jIdx.val jIdx.isLt
        change (if h : (colList J).idxOf (colList J)[jIdx] < (colList J).length then
          v ⟨(colList J).idxOf (colList J)[jIdx], h⟩ else 0) = v jIdx
        simp only [hidx, jIdx.isLt, ↓reduceDIte]
      have hc_supp : ∀ j : Fin n, J.mem j = false → c j = 0 := by
        intro j hj
        have hnot : j ∉ colList J := fun hm => by
          have ht := (mem_colList_iff J j).mp hm; rw [hj] at ht; exact absurd ht (by decide)
        have hge : ¬ ((colList J).idxOf j < (colList J).length) := fun hlt => hnot (mem_of_idxOf_lt_length j hlt)
        simp only [c, hge, ↓reduceDIte]
      have hc_ker : ∀ r : Fin m, sumFin (fun j : Fin n => A r j * c j) = 0 := by
        intro r
        have hsupp_r : ∀ q : Fin n, J.mem q = false → A r q * c q = 0 := by
          intro q hq; rw [hc_supp q hq, DiscreteField.mul_zero]
        rw [sumFin_eq_sumFin_colList (fun q => A r q * c q) J hsupp_r]
        have hstep1 :
            sumFin (fun jIdx : Fin (colList J).length => A r (colList J)[jIdx] * c (colList J)[jIdx]) =
            sumFin (fun jIdx : Fin (colList J).length =>
              sumFin (fun iIdx : Fin (colList I).length =>
                A r (colList I)[iIdx] * (B iIdx jIdx * v jIdx))) := by
          apply sumFin_congr
          intro jIdx
          have hj_mem : J.mem (colList J)[jIdx] = true :=
            (mem_colList_iff J _).mp (List.getElem_mem jIdx.isLt)
          rw [hc_get jIdx, hcoeff_spec (colList J)[jIdx] hj_mem r, ← sumFin_mul_right]
          apply sumFin_congr
          intro iIdx
          exact DiscreteField.mul_assoc _ _ _
        rw [hstep1, sumFin_comm]
        apply sumFin_eq_zero
        intro iIdx
        rw [sumFin_mul_left, hv_ker iIdx, DiscreteField.mul_zero]
      have hc0 := hJ c hc_supp hc_ker (colList J)[j0]
      rw [hc_get j0] at hc0
      exact hj0 hc0

theorem linear_matroid_valid {m n : Nat} (A : Fin m → Fin n → F) (I : FinSubset n) :
    (linearMatroid A).indep I = true ↔ ColLinIndep A I :=
  colLinIndepBool_eq_true_iff A I

/-- No linearly independent column subset of an `m × n` matrix can have cardinality exceeding `m`. -/
theorem linearMatroid_card_le_rows {m n : Nat} (A : Fin m → Fin n → F) {I : FinSubset n}
    (hI : (linearMatroid A).indep I = true) : card I ≤ m := by
  if hle : card I ≤ m then
    exact hle
  else
    have hlt : m < (colList I).length := by rw [colList_length I]; omega
    obtain ⟨v, hv⟩ := gaussKernel_isSome_of_lt hlt (subMatrix A I)
    have hnone : (gaussKernel (subMatrix A I)).isNone = true := hI
    rw [hv] at hnone
    simp at hnone

/-- Rank of any linear matroid of an `m × n` matrix is bounded above by `m`. -/
theorem linearMatroid_rk_le_rows {m n : Nat} (A : Fin m → Fin n → F) (S : FinSubset n) :
    rk (linearMatroid A) S ≤ m := by
  obtain ⟨I, _, hI, hcard⟩ := exists_indep_card_eq_rk (linearMatroid A) S
  rw [← hcard]
  exact linearMatroid_card_le_rows A hI

end LinearMatroid

/-! ## 5. Uniform Matroids `U_{k,n}` and Exact Duality `(U_{k,n})* = U_{n-k, n}` -/

/-- **Uniform Matroid `U_{k,n}`:** independent sets are all subsets of cardinality `≤ k`. -/
def uniformMatroid (k n : Nat) : FinMatroid n where
  indep I := decide (card I ≤ k)
  indep_empty := by simp [card_empty]
  indep_hereditary := by
    intro I J hJ hIJ
    simp only [decide_eq_true_eq] at hJ ⊢
    exact Nat.le_trans (card_mono hIJ) hJ
  indep_augment := by
    intro I J hI hJ hlt
    simp only [decide_eq_true_eq] at hI hJ
    obtain ⟨e, heJ, heI⟩ := exists_mem_sdiff_of_card_lt hlt
    refine ⟨e, heJ, heI, ?_⟩
    simp only [decide_eq_true_eq, card_insert_of_not_mem heI]
    omega

theorem uniform_matroid_rank (k n : Nat) (A : FinSubset n) :
    rk (uniformMatroid k n) A = min k (card A) := by
  -- Use rk_eq_card_of_maxIndepIn on a maximal independent subset B ⊆ A!
  obtain ⟨B, hB⟩ := exists_maxIndepIn (uniformMatroid k n).toHereditaryFamily A
  have hrk := rk_eq_card_of_maxIndepIn (uniformMatroid k n) hB
  have hBk : card B ≤ k := decide_eq_true_eq.mp hB.2.1
  have hBA : card B ≤ card A := card_mono hB.1
  if heq : B = A then
    rw [hrk, heq, Nat.min_eq_right (heq ▸ hBk)]
  else
    have hlt : card B < card A := card_lt_of_ssubset hB.1 heq
    obtain ⟨e, heA, heB⟩ := exists_mem_sdiff_of_card_lt hlt
    have hno := ((isMaxIndepIn_iff_no_insert (uniformMatroid k n).toHereditaryFamily A B).mp hB).2.2 e heA heB
    have hnot : ¬ (card (insert e B) ≤ k) := fun hle => by
      have ht : (uniformMatroid k n).indep (insert e B) = true := decide_eq_true_eq.mpr hle
      rw [ht] at hno; exact absurd hno (by decide)
    have hci := card_insert_of_not_mem heB
    have hBk_eq : card B = k := by omega
    rw [hrk, hBk_eq, Nat.min_eq_left (by omega)]

theorem dual_uniform_matroid {k n : Nat} (hk : k ≤ n) :
    dualMatroid (uniformMatroid k n) = uniformMatroid (n - k) n := by
  ext I
  rw [show (dualMatroid (uniformMatroid k n)).indep I = dualIndep (uniformMatroid k n) I from rfl]
  rw [dualIndep_eq_decide_dualRankFn]
  unfold dualRankFn
  rw [uniform_matroid_rank k n (compl I), uniform_matroid_rank k n univ, card_univ]
  have hcc := card_compl I
  change decide (card I + min k (card (compl I)) - min k n = card I) = decide (card I ≤ n - k)
  by_cases hle : card I ≤ n - k
  · have h1 : card I + min k (card (compl I)) - min k n = card I := by omega
    simp [hle, h1]
  · have h1 : card I + min k (card (compl I)) - min k n ≠ card I := by omega
    simp [hle, h1]

/-! ## 6. Binary Field `GF2` and the Fano Matroid `F_7` -/

/-- The finite field `𝔽_2` of two elements, choice-free. -/
structure GF2 where
  val : Bool
deriving DecidableEq

instance : Zero GF2 := ⟨⟨false⟩⟩
instance : One GF2 := ⟨⟨true⟩⟩
instance : Add GF2 := ⟨fun a b => ⟨xor a.val b.val⟩⟩
instance : Mul GF2 := ⟨fun a b => ⟨a.val && b.val⟩⟩
instance : Neg GF2 := ⟨fun a => a⟩

instance : DiscreteField GF2 where
  decEq := inferInstance
  inv a := a
  add_assoc a b c := by cases a; cases b; cases c; rename_i x y z; cases x <;> cases y <;> cases z <;> rfl
  zero_add a := by cases a; rename_i x; cases x <;> rfl
  add_comm a b := by cases a; cases b; rename_i x y; cases x <;> cases y <;> rfl
  add_neg_cancel a := by cases a; rename_i x; cases x <;> rfl
  mul_assoc a b c := by cases a; cases b; cases c; rename_i x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul a := by cases a; rename_i x; cases x <;> rfl
  mul_comm a b := by cases a; cases b; rename_i x y; cases x <;> cases y <;> rfl
  left_distrib a b c := by cases a; cases b; cases c; rename_i x y z; cases x <;> cases y <;> cases z <;> rfl
  zero_ne_one := by decide
  mul_inv_cancel a ha := by
    cases a with | mk x =>
      cases x with
      | false => exact absurd rfl ha
      | true => rfl

/-- Standard `3 × 7` binary representation matrix of the **Fano Matroid `F_7`**
(columns = the 7 nonzero vectors of `𝔽_2^3`: `001, 010, 011, 100, 101, 110, 111`). -/
def fanoMatrix : Fin 3 → Fin 7 → GF2 := fun r c =>
  ⟨((c.val + 1) >>> (2 - r.val)) % 2 == 1⟩

/-- The **Fano Matroid `F_7`** as a `GF2`-representable linear matroid on `Fin 7`. -/
def fanoMatroid : FinMatroid 7 :=
  linearMatroid fanoMatrix

/-- Fast exact combinatorial predicate for independence in `F_7`:
`I` is independent iff no nonempty subset `S ⊆ I` has zero column-XOR over `𝔽_2^3`. -/
def fanoZeroSum (S : FinSubset 7) : Bool :=
  (finList 3).all (fun r =>
    ((finList 7).foldr (fun c acc => if S.mem c then xor (fanoMatrix r c).val acc else acc) false) == false)

def fanoIndepFast (I : FinSubset 7) : Bool :=
  decide (card I ≤ 3) &&
  (allSubsets 7).all (fun S => !subsetBool S I || decide (card S = 0) || !fanoZeroSum S)

/-- Helper: `sumFin` over `GF2` equals iterative `xor` over `finList`. -/
private theorem sumFin_gf2_eq_foldr {k : Nat} (f : Fin k → GF2) :
    (sumFin f).val = (finList k).foldr (fun j acc => xor (f j).val acc) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin_succ, finList, List.foldr_cons]
    change xor (f 0).val (sumFin (fun j => f j.succ)).val = _
    rw [ih (fun j => f j.succ)]
    congr 1
    have hmap : ∀ (l : List (Fin k)),
        l.foldr (fun j acc => xor (f j.succ).val acc) false =
        (l.map Fin.succ).foldr (fun j acc => xor (f j).val acc) false := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ihl => simp [List.map_cons, ihl]
    exact hmap (finList k)

/-- Exact equivalence between `fanoMatroid.indep` (via Gaussian elimination) and `fanoIndepFast`
(via nonexistence of a nonempty zero-XOR subcollection of columns). -/
theorem fanoMatroid_indep_eq_fast (I : FinSubset 7) :
    fanoMatroid.indep I = fanoIndepFast I := by
  have hiff : fanoMatroid.indep I = true ↔ fanoIndepFast I = true := by
    rw [fanoMatroid, linear_matroid_valid]
    unfold fanoIndepFast
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · intro hlin
      have hcard3 : card I ≤ 3 :=
        linearMatroid_card_le_rows fanoMatrix ((linear_matroid_valid fanoMatrix I).mpr hlin)
      refine ⟨hcard3, ?_⟩
      intro S _
      cases hsub : subsetBool S I with
      | false => simp
      | true =>
        cases h0 : decide (card S = 0) with
        | true => simp
        | false =>
          simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
          cases hz : fanoZeroSum S with
          | false => rfl
          | true =>
            exfalso
            have hSsub : Subset S I := (subsetBool_eq_true_iff S I).mp hsub
            have hSpos : 0 < card S := by
              have hne : card S ≠ 0 := fun h => by rw [decide_eq_true_eq.mpr h] at h0; exact absurd h0 (by decide)
              omega
            obtain ⟨j0, hj0⟩ := exists_mem_of_card_pos hSpos
            let c : Fin 7 → GF2 := fun j => ⟨S.mem j⟩
            have hc_supp : ∀ j : Fin 7, I.mem j = false → c j = 0 := by
              intro j hj
              cases hSj : S.mem j with
              | false => simp only [c, hSj]; rfl
              | true => have := hSsub j hSj; rw [hj] at this; exact absurd this (by decide)
            have hc_ker : ∀ r : Fin 3, sumFin (fun j : Fin 7 => fanoMatrix r j * c j) = 0 := by
              intro r
              have hzr := (List.all_eq_true.mp hz) r (mem_finList r)
              have hval : (sumFin (fun j : Fin 7 => fanoMatrix r j * c j)).val = false := by
                rw [sumFin_gf2_eq_foldr]
                have heq_fold : ∀ (l : List (Fin 7)),
                    l.foldr (fun j acc => xor (fanoMatrix r j * c j).val acc) false =
                    l.foldr (fun j acc => if S.mem j then xor (fanoMatrix r j).val acc else acc) false := by
                  intro l; induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    simp only [List.foldr_cons, ih]
                    have hmul : (fanoMatrix r x * c x).val = ((fanoMatrix r x).val && S.mem x) := rfl
                    rw [hmul]
                    cases hSx : S.mem x <;> simp
                rw [heq_fold (finList 7)]
                exact beq_iff_eq.mp hzr
              cases hs : sumFin (fun j : Fin 7 => fanoMatrix r j * c j) with
              | mk b => rw [hs] at hval; simp only at hval; subst hval; rfl
            have hc0 := hlin c hc_supp hc_ker j0
            have : (c j0).val = false := congrArg GF2.val hc0
            change S.mem j0 = false at this
            rw [hj0] at this; exact absurd this (by decide)
    · rintro ⟨_, hall⟩
      intro c hsupp hker j
      let S : FinSubset 7 := ⟨fun q => (c q).val⟩
      have hSsub : Subset S I := by
        intro q hq
        cases hIq : I.mem q with
        | true => rfl
        | false =>
          have h0 := congrArg GF2.val (hsupp q hIq)
          change S.mem q = false at h0
          rw [h0] at hq; exact absurd hq (by decide)
      have hSzero : fanoZeroSum S = true := by
        unfold fanoZeroSum
        rw [List.all_eq_true]
        intro r _
        have hr0 : (sumFin (fun q : Fin 7 => fanoMatrix r q * c q)).val = false :=
          congrArg GF2.val (hker r)
        rw [sumFin_gf2_eq_foldr] at hr0
        have heq_fold : ∀ (l : List (Fin 7)),
            l.foldr (fun q acc => xor (fanoMatrix r q * c q).val acc) false =
            l.foldr (fun q acc => if S.mem q then xor (fanoMatrix r q).val acc else acc) false := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.foldr_cons, ih]
            cases hSx : S.mem x with
            | true =>
              change xor ((fanoMatrix r x).val && (c x).val) _ = _
              change (c x).val = true at hSx
              simp [hSx]
            | false =>
              change xor ((fanoMatrix r x).val && (c x).val) _ = _
              change (c x).val = false at hSx
              simp [hSx]
        rw [← heq_fold (finList 7), hr0]
        rfl
      have hcheck := hall S (mem_allSubsets S)
      rw [(subsetBool_eq_true_iff S I).mpr hSsub, hSzero] at hcheck
      simp only [Bool.not_true, Bool.false_or, Bool.or_false, decide_eq_true_eq] at hcheck
      have hSemp : S = empty := (card_eq_zero_iff S).mp hcheck
      have hval : (c j).val = false := by
        have := congrArg (fun X => X.mem j) hSemp
        exact this
      cases hcj : c j with
      | mk b => rw [hcj] at hval; simp only at hval; subst hval; rfl
  cases h1 : fanoMatroid.indep I <;> cases h2 : fanoIndepFast I
  · rfl
  · have ht := hiff.mpr h2; rw [h1] at ht; exact absurd ht (by decide)
  · have ht := hiff.mp h1; rw [h2] at ht; exact absurd ht (by decide)
  · rfl

/-- Standard basis `B₀ = {0, 1, 3}` (vectors `001, 010, 100`) of the Fano matroid `F_7`. -/
def fanoStdBasis : FinSubset 7 :=
  insert ⟨0, by decide⟩ (insert ⟨1, by decide⟩ (singleton ⟨3, by decide⟩))

theorem fano_stdBasis_indep : fanoMatroid.indep fanoStdBasis = true := by
  rw [fanoMatroid_indep_eq_fast]; decide

/-- Rank of the Fano matroid `F_7` is exactly `3`. -/
theorem fano_rank_eq_three : rk fanoMatroid univ = 3 := by
  have hle : rk fanoMatroid univ ≤ 3 := linearMatroid_rk_le_rows fanoMatrix univ
  have hge : card fanoStdBasis ≤ rk fanoMatroid univ :=
    card_le_rk_of_indep fanoMatroid (subset_univ fanoStdBasis) fano_stdBasis_indep
  have hcard : card fanoStdBasis = 3 := by decide
  omega

/-- Dual rank of the Fano matroid `(F_7)*` is exactly `4`. -/
theorem fano_dual_rank_eq_four : rk (dualMatroid fanoMatroid) univ = 4 := by
  have h := dual_rk_univ fanoMatroid
  rw [fano_rank_eq_three] at h
  omega

/-- Fast predicate for bases of `F_7`: independent subsets of cardinality `3`. -/
def fanoBasisFast (B : FinSubset 7) : Bool :=
  decide (card B = 3) && fanoIndepFast B

theorem fano_isBasisBool_eq_fast (B : FinSubset 7) :
    isBasisBool fanoMatroid.toHereditaryFamily B = fanoBasisFast B := by
  have hiff : isBasisBool fanoMatroid.toHereditaryFamily B = true ↔ fanoBasisFast B = true := by
    rw [isBasisBool_eq_true_iff]
    unfold fanoBasisFast
    rw [Bool.and_eq_true, decide_eq_true_eq, ← fanoMatroid_indep_eq_fast]
    constructor
    · intro hB
      have hcard : card B = rk fanoMatroid univ :=
        (rk_eq_card_of_maxIndepIn fanoMatroid
          ((isBasis_iff_isMaxIndepIn_univ fanoMatroid.toHereditaryFamily B).mp hB)).symm
      rw [fano_rank_eq_three] at hcard
      exact ⟨hcard, hB.1⟩
    · rintro ⟨hcard, hBind⟩
      obtain ⟨B₀, hB₀⟩ := exists_basis fanoMatroid.toHereditaryFamily
      have hB₀_card : card B₀ = rk fanoMatroid univ :=
        (rk_eq_card_of_maxIndepIn fanoMatroid
          ((isBasis_iff_isMaxIndepIn_univ fanoMatroid.toHereditaryFamily B₀).mp hB₀)).symm
      rw [fano_rank_eq_three] at hB₀_card
      exact isBasis_of_indep_of_card_eq fanoMatroid hB₀ hBind (by omega)
  cases h1 : isBasisBool fanoMatroid.toHereditaryFamily B <;> cases h2 : fanoBasisFast B
  · rfl
  · have ht := hiff.mpr h2; rw [h1] at ht; exact absurd ht (by decide)
  · have ht := hiff.mp h1; rw [h2] at ht; exact absurd ht (by decide)
  · rfl

/-- The Fano matroid `F_7` has exactly `28` bases (`C(7, 3) - 7 = 35 - 7 = 28`). -/
theorem fano_num_bases :
    ((allSubsets 7).filter (isBasisBool fanoMatroid.toHereditaryFamily)).length = 28 := by
  have hfilt : (allSubsets 7).filter (isBasisBool fanoMatroid.toHereditaryFamily) =
               (allSubsets 7).filter fanoBasisFast := by
    apply List.filter_congr
    intro B _
    exact fano_isBasisBool_eq_fast B
  rw [hfilt]
  decide

/-- The Fano matroid `F_7` has exactly `7` dependent triples (the 7 lines of the Fano plane). -/
theorem fano_seven_lines :
    ((allSubsets 7).filter (fun C => decide (card C = 3) && !fanoMatroid.indep C)).length = 7 := by
  have hfilt : (allSubsets 7).filter (fun C => decide (card C = 3) && !fanoMatroid.indep C) =
               (allSubsets 7).filter (fun C => decide (card C = 3) && !fanoIndepFast C) := by
    apply List.filter_congr
    intro C _
    rw [fanoMatroid_indep_eq_fast C]
  rw [hfilt]
  decide

end UniversalMatroid
