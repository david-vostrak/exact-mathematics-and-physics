-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import OrderedFieldCore

namespace UnifiedKissing

/-!
# Universal `d`-Dimensional Algebraic Gegenbauer Positive Definiteness

Proves positive definiteness of the integer-scaled Gegenbauer polynomials `gegenQ d k`
on the unit sphere `S^{d-1}(R)` for **every** dimension `d ≥ 2`, **every** degree `k : Nat`,
and **every** linearly ordered commutative ring `O : ORing R`, with zero `Mathlib`, zero
`Classical.choice`, zero real analysis, and zero complex extensions.

## Proof Method (3-Term Traceless Harmonic Tensor Recurrence)

For unit `x ∈ S^{d-1}(R)`, define rank-`k` tensors `harmTensor C d k x : (Fin k → Fin d) → R` by:
- `H₀(x)() = 1`,
- `H₁(x)(i) = x_i`,
- `H_{k+2}(x)(f) = (d + 2k) ∑_{r : Fin (k+2)} x_{f(r)} H_{k+1}(x)(delAt r f)`
  `                - R(d, k+1) ∑_{p : Fin (k+2)} ∑_{q : Fin (k+1)} δ(f(p), f((finSuccAbove p) q)) H_k(x)(delAt q (delAt p f))`
where `R(d, 1) = 1` and `R(d, m+2) = (m+2) * (d + m - 1)`.

By simultaneous structural induction on `k`:
1. `harmTensor_symm`: `H_k(x)` is invariant under all bijections `Fin k ≃ Fin k`.
2. `harmTensor_radial`: `∑_a x_a H_k(x)(fCons a g) = R(d, k) • H_{k-1}(x)(g)` (for `k ≥ 1`).
3. `harmTensor_traceless`: `∑_a H_k(x)(fCons a (fCons a g)) = 0` (for `k ≥ 2`).

Pairing `H_k(x)` against `y^{⊗ k}` gives `frob(H_k(x), y^{⊗ k}) = gegenQ d k ⟨x, y⟩`, while
tracelessness kills every `δ`-term in `H_k(y)`, giving
`frob(H_k(x), H_k(y)) = alphaCoeff d k • gegenQ d k ⟨x, y⟩` with `alphaCoeff d k > 0`.
Summing over `x, y ∈ X` yields `alphaCoeff d k • ∑_{x,y} gegenQ d k ⟨x, y⟩ = frob(S, S) ≥ 0`,
and cancelling `alphaCoeff d k > 0` proves universal Gegenbauer positive definiteness.
-/

-- ============================================================================
-- Section 1: Finite Permutations, Tuple Insertion/Deletion, and Sum Reindexing
-- ============================================================================

/-- Standard `succAbove` injection `Fin k → Fin (k + 1)` skipping `p` (zero Mathlib). -/
def finSuccAbove {k : Nat} (p : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.castSucc < p then i.castSucc else i.succ

theorem finSuccAbove_zero {k : Nat} (i : Fin k) :
    (finSuccAbove (0 : Fin (k + 1))) i = i.succ := by
  unfold finSuccAbove
  have h : ¬ (i.castSucc < (0 : Fin (k + 1))) := by simp [Fin.lt_def]
  simp [h]

theorem finSuccAbove_ne {k : Nat} (p : Fin (k + 1)) (i : Fin k) :
    (finSuccAbove p) i ≠ p := by
  unfold finSuccAbove
  by_cases h : i.castSucc < p
  · simp only [h, ↓reduceIte]
    intro heq
    have hlt : i.castSucc.val < p.val := h
    have hv : i.castSucc.val = p.val := congrArg Fin.val heq
    omega
  · simp only [h, ↓reduceIte]
    intro heq
    have hge : p.val ≤ i.val := by simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
    have hv : i.val + 1 = p.val := congrArg Fin.val heq
    omega

/-- Explicit bijection `Fin k ≃ Fin k` (zero Mathlib). -/
structure FinPerm (k : Nat) where
  toFun : Fin k → Fin k
  invFun : Fin k → Fin k
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace FinPerm

def refl (k : Nat) : FinPerm k where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def comp {k : Nat} (σ τ : FinPerm k) : FinPerm k where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by simp [σ.left_inv, τ.left_inv]
  right_inv := fun i => by simp [σ.right_inv, τ.right_inv]

theorem inj {k : Nat} (σ : FinPerm k) {i j : Fin k} (h : σ.toFun i = σ.toFun j) : i = j := by
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at h1
  exact h1

/-- Swap positions `0` and `1` in `Fin (k + 2)`. -/
def swap01 (k : Nat) : FinPerm (k + 2) where
  toFun := fun i =>
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else i
  invFun := fun i =>
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else i
  left_inv := fun i => by
    apply Fin.ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h0, h1]
  right_inv := fun i => by
    apply Fin.ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h0, h1]

end FinPerm

/-- Prepend a coordinate to a `Fin k`-indexed tuple. -/
def fCons {α : Type} {k : Nat} (a : α) (f : Fin k → α) : Fin (k + 1) → α :=
  fun i => Fin.cases a f i

theorem fCons_zero {α : Type} {k : Nat} (a : α) (f : Fin k → α) :
    fCons a f 0 = a := rfl

theorem fCons_succ {α : Type} {k : Nat} (a : α) (f : Fin k → α) (i : Fin k) :
    fCons a f i.succ = f i := rfl

/-- Delete index `r` from a `Fin (k + 1)`-indexed tuple using `finSuccAbove`. -/
def delAt {α : Type} {k : Nat} (r : Fin (k + 1)) (f : Fin (k + 1) → α) : Fin k → α :=
  fun i => f ((finSuccAbove r) i)

/-- Insert value `a` at position `r` into a `Fin k`-indexed tuple. -/
def insAt {α : Type} {k : Nat} (r : Fin (k + 1)) (a : α) (g : Fin k → α) : Fin (k + 1) → α :=
  fun i =>
    if hlt : i.val < r.val then g ⟨i.val, by omega⟩
    else if hgt : r.val < i.val then g ⟨i.val - 1, by omega⟩
    else a

theorem delAt_zero_fCons {α : Type} {k : Nat} (a : α) (f : Fin k → α) :
    delAt (0 : Fin (k + 1)) (fCons a f) = f := by
  funext i
  unfold delAt finSuccAbove
  have h : ¬ (i.castSucc < (0 : Fin (k + 1))) := by simp [Fin.lt_def]
  simp [h, fCons]

theorem delAt_succ_fCons {α : Type} {k : Nat} (r : Fin (k + 1)) (a : α) (f : Fin (k + 1) → α) :
    delAt r.succ (fCons a f) = fCons a (delAt r f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · show fCons a f ((finSuccAbove r.succ) 0) = a
    have h0 : (finSuccAbove r.succ) 0 = 0 := by
      apply Fin.ext
      simp [finSuccAbove]
    rw [h0]; rfl
  · intro j
    show fCons a f ((finSuccAbove r.succ) j.succ) = f ((finSuccAbove r) j)
    have hs : (finSuccAbove r.succ) j.succ = ((finSuccAbove r) j).succ := by
      apply Fin.ext
      simp only [finSuccAbove, Fin.val_succ]
      by_cases h : j.castSucc < r
      · have h' : j.succ.castSucc < r.succ := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
        simp [h]
      · have h' : ¬ (j.succ.castSucc < r.succ) := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
        simp [h]
    rw [hs]; rfl

theorem insAt_self {α : Type} {k : Nat} (r : Fin (k + 1)) (a : α) (g : Fin k → α) :
    insAt r a g r = a := by
  unfold insAt
  simp

theorem delAt_insAt {α : Type} {k : Nat} (r : Fin (k + 1)) (a : α) (g : Fin k → α) :
    delAt r (insAt r a g) = g := by
  funext i
  unfold delAt insAt
  simp only [finSuccAbove]
  by_cases h : i.castSucc < r
  · have hv : i.val < r.val := h
    simp only [h, ↓reduceIte, Fin.val_castSucc, hv, ↓reduceDIte]
  · have hv1 : ¬ (i.val + 1 < r.val) := by
      simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
    have hv2 : r.val < i.val + 1 := by
      simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
    simp only [h, ↓reduceIte, Fin.val_succ, hv1, ↓reduceDIte, hv2]
    congr 1

theorem insAt_zero {α : Type} {k : Nat} (a : α) (g : Fin k → α) :
    insAt (0 : Fin (k + 1)) a g = fCons a g := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold insAt; simp [fCons]
  · intro j
    unfold insAt; simp [fCons]

theorem insAt_succ_fCons {α : Type} {k : Nat} (r : Fin (k + 1)) (a b : α) (g : Fin k → α) :
    insAt r.succ a (fCons b g) = fCons b (insAt r a g) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · unfold insAt
    simp [fCons]
  · intro j
    unfold insAt
    simp only [fCons_succ, Fin.val_succ]
    by_cases hlt : j.val < r.val
    · have hlt' : j.val + 1 < r.val + 1 := by omega
      simp only [hlt', ↓reduceDIte, hlt]
      show fCons b g (⟨j.val, by omega⟩ : Fin k).succ = g ⟨j.val, by omega⟩
      rfl
    · by_cases hgt : r.val < j.val
      · have hlt' : ¬ (j.val + 1 < r.val + 1) := by omega
        have hgt' : r.val + 1 < j.val + 1 := by omega
        simp only [hlt', ↓reduceDIte, hgt', hlt, hgt]
        have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨j.val - 1, by omega⟩ : Fin k).succ := by
          apply Fin.ext; simp; omega
        rw [heq]; rfl
      · have hlt' : ¬ (j.val + 1 < r.val + 1) := by omega
        have hgt' : ¬ (r.val + 1 < j.val + 1) := by omega
        simp only [hlt', hgt', hlt, hgt, ↓reduceDIte]

/-- Permutation bringing index `r` to position `0` and preserving the order of all other indices. -/
def moveToFront {k : Nat} (r : Fin (k + 1)) : FinPerm (k + 1) where
  toFun := fun i => Fin.cases r (fun j => (finSuccAbove r) j) i
  invFun := fun i =>
    if hlt : i.val < r.val then ⟨i.val + 1, by omega⟩
    else if hgt : r.val < i.val then ⟨i.val, by omega⟩
    else 0
  left_inv := fun i => by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp only [Fin.cases_succ, finSuccAbove]
      by_cases h : j.castSucc < r
      · have hv : j.val < r.val := h
        simp only [h, ↓reduceIte, Fin.val_castSucc, hv, ↓reduceDIte]
        apply Fin.ext; simp
      · have hv1 : ¬ (j.val + 1 < r.val) := by simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
        have hv2 : r.val < j.val + 1 := by simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
        simp only [h, ↓reduceIte, Fin.val_succ, hv1, ↓reduceDIte, hv2]
        apply Fin.ext; simp
  right_inv := fun i => by
    by_cases hlt : i.val < r.val
    · simp only [hlt, ↓reduceDIte]
      have hsucc : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = (⟨i.val, by omega⟩ : Fin k).succ := by
        apply Fin.ext; simp
      rw [hsucc, Fin.cases_succ]
      simp only [finSuccAbove]
      have hc : (⟨i.val, by omega⟩ : Fin k).castSucc < r := hlt
      simp only [hc, ↓reduceIte]
      apply Fin.ext; simp
    · by_cases hgt : r.val < i.val
      · simp only [hlt, hgt, ↓reduceDIte]
        have hsucc : (⟨i.val, by omega⟩ : Fin (k + 1)) = (⟨i.val - 1, by omega⟩ : Fin k).succ := by
          apply Fin.ext; simp; omega
        rw [hsucc, Fin.cases_succ]
        simp only [finSuccAbove]
        have hc : ¬ ((⟨i.val - 1, by omega⟩ : Fin k).castSucc < r) := by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
        simp only [hc, ↓reduceIte]
        apply Fin.ext; simp; omega
      · simp only [hlt, hgt, ↓reduceDIte, Fin.cases_zero]
        apply Fin.ext; omega

theorem insAt_eq_fCons_comp_inv {α : Type} {k : Nat} (r : Fin (k + 1)) (a : α) (g : Fin k → α) :
    insAt r a g = fun i => fCons a g ((moveToFront r).invFun i) := by
  funext i
  unfold insAt moveToFront
  by_cases hlt : i.val < r.val
  · simp only [hlt, ↓reduceDIte]
    have hsucc : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = (⟨i.val, by omega⟩ : Fin k).succ := by
      apply Fin.ext; simp
    rw [hsucc, fCons_succ]
  · by_cases hgt : r.val < i.val
    · simp only [hlt, hgt, ↓reduceDIte]
      have hsucc : (⟨i.val, by omega⟩ : Fin (k + 1)) = (⟨i.val - 1, by omega⟩ : Fin k).succ := by
        apply Fin.ext; simp; omega
      rw [hsucc, fCons_succ]
    · simp only [hlt, hgt, ↓reduceDIte, fCons_zero]

/-- Inverse of `finSuccAbove p` on `q ≠ p`. -/
def predAbove {k : Nat} (p q : Fin (k + 1)) (hne : q ≠ p) : Fin k :=
  if hlt : q.val < p.val then ⟨q.val, by omega⟩
  else ⟨q.val - 1, by
    have hv : q.val ≠ p.val := fun h => hne (Fin.ext h)
    omega⟩

theorem succAbove_predAbove {k : Nat} (p q : Fin (k + 1)) (hne : q ≠ p) :
    (finSuccAbove p) (predAbove p q hne) = q := by
  unfold predAbove finSuccAbove
  by_cases hlt : q.val < p.val
  · simp only [hlt, ↓reduceDIte]
    have hc : (⟨q.val, by omega⟩ : Fin k).castSucc < p := hlt
    simp only [hc, ↓reduceIte]; apply Fin.ext; rfl
  · simp only [hlt, ↓reduceDIte]
    have hv : q.val ≠ p.val := fun h => hne (Fin.ext h)
    have hc : ¬ ((⟨q.val - 1, by omega⟩ : Fin k).castSucc < p) := by
      simp only [Fin.lt_def, Fin.val_castSucc]; omega
    simp only [hc, ↓reduceIte]; apply Fin.ext; simp; omega

theorem predAbove_succAbove {k : Nat} (p : Fin (k + 1)) (i : Fin k) :
    predAbove p ((finSuccAbove p) i) (finSuccAbove_ne p i) = i := by
  unfold predAbove finSuccAbove
  by_cases h : i.castSucc < p
  · have hv : i.val < p.val := h
    simp only [h, ↓reduceIte, Fin.val_castSucc, hv, ↓reduceDIte]
  · have hv : ¬ (i.val + 1 < p.val) := by simp only [Fin.lt_def, Fin.val_castSucc] at h; omega
    simp only [h, ↓reduceIte, Fin.val_succ, hv, ↓reduceDIte]
    apply Fin.ext; simp

/-- Given `σ : FinPerm (k + 1)` and `r : Fin (k + 1)`, induces `τ : FinPerm k` on the complement of `r` and `σ r`. -/
def delPerm {k : Nat} (σ : FinPerm (k + 1)) (r : Fin (k + 1)) : FinPerm k where
  toFun := fun i =>
    predAbove (σ.toFun r) (σ.toFun ((finSuccAbove r) i)) (fun heq => finSuccAbove_ne r i (σ.inj heq))
  invFun := fun j =>
    predAbove r (σ.invFun ((finSuccAbove (σ.toFun r)) j)) (fun heq => by
      have h1 := congrArg σ.toFun heq
      rw [σ.right_inv] at h1
      exact finSuccAbove_ne (σ.toFun r) j h1)
  left_inv := fun i => by
    have hne : σ.toFun ((finSuccAbove r) i) ≠ σ.toFun r := fun heq => finSuccAbove_ne r i (σ.inj heq)
    have h1 := succAbove_predAbove (σ.toFun r) (σ.toFun ((finSuccAbove r) i)) hne
    have h2 : σ.invFun ((finSuccAbove (σ.toFun r)) (predAbove (σ.toFun r) (σ.toFun ((finSuccAbove r) i)) hne)) = (finSuccAbove r) i := by
      rw [h1, σ.left_inv]
    simp only [h2]
    exact predAbove_succAbove r i
  right_inv := fun j => by
    have hne : σ.invFun ((finSuccAbove (σ.toFun r)) j) ≠ r := fun heq => by
      have h1 := congrArg σ.toFun heq
      rw [σ.right_inv] at h1
      exact finSuccAbove_ne (σ.toFun r) j h1
    have h1 := succAbove_predAbove r (σ.invFun ((finSuccAbove (σ.toFun r)) j)) hne
    have h2 : σ.toFun ((finSuccAbove r) (predAbove r (σ.invFun ((finSuccAbove (σ.toFun r)) j)) hne)) = (finSuccAbove (σ.toFun r)) j := by
      rw [h1, σ.right_inv]
    simp only [h2]
    exact predAbove_succAbove (σ.toFun r) j

theorem succAbove_delPerm {k : Nat} (σ : FinPerm (k + 1)) (r : Fin (k + 1)) (i : Fin k) :
    (finSuccAbove (σ.toFun r)) ((delPerm σ r).toFun i) = σ.toFun ((finSuccAbove r) i) :=
  succAbove_predAbove (σ.toFun r) (σ.toFun ((finSuccAbove r) i)) (fun heq => finSuccAbove_ne r i (σ.inj heq))

theorem fSum_split {R : Type} (C : CRing R) {n : Nat} (j : Fin (n + 1)) (h : Fin (n + 1) → R) :
    C.fSum h = C.add (h j) (C.fSum (fun i : Fin n => h ((finSuccAbove j) i))) := by
  induction n with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp [CRing.fSum, C.add_zero]
  | succ n ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j'
      show C.add (h 0) (C.fSum (fun i => h i.succ)) =
           C.add (h j'.succ) (C.fSum (fun i => h ((finSuccAbove j'.succ) i)))
      rw [ih j' (fun i => h i.succ)]
      have h0 : (finSuccAbove j'.succ) 0 = 0 := by apply Fin.ext; simp [finSuccAbove]
      have hs : ∀ i : Fin n, (finSuccAbove j'.succ) i.succ = ((finSuccAbove j') i).succ := by
        intro i; apply Fin.ext
        simp only [finSuccAbove, Fin.val_succ]
        by_cases hlt : i.castSucc < j'
        · simp [hlt]
        · simp [hlt]
      show C.add (h 0) (C.add (h j'.succ) (C.fSum (fun i => h ((finSuccAbove j') i).succ))) =
           C.add (h j'.succ) (C.add (h ((finSuccAbove j'.succ) 0)) (C.fSum (fun i => h ((finSuccAbove j'.succ) i.succ))))
      rw [h0, C.fSum_congr (fun i => h ((finSuccAbove j'.succ) i.succ)) (fun i => h ((finSuccAbove j') i).succ) (fun i => congrArg h (hs i))]
      rw [← C.add_assoc, C.add_comm (h 0) (h j'.succ), C.add_assoc]

theorem fSum_perm {R : Type} (C : CRing R) {n : Nat} (σ : FinPerm n) (g : Fin n → R) :
    C.fSum (fun i => g (σ.toFun i)) = C.fSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let r := σ.invFun 0
    have hr : σ.toFun r = 0 := σ.right_inv 0
    rw [fSum_split C r (fun i => g (σ.toFun i)), hr]
    show C.add (g 0) (C.fSum (fun i => g (σ.toFun ((finSuccAbove r) i)))) =
         C.add (g 0) (C.fSum (fun i => g i.succ))
    have hrew : ∀ i : Fin n, g (σ.toFun ((finSuccAbove r) i)) = g ((delPerm σ r).toFun i).succ := by
      intro i
      rw [← succAbove_delPerm σ r i, hr]
      rfl
    rw [C.fSum_congr _ _ hrew, ih (delPerm σ r) (fun i => g i.succ)]

-- ============================================================================
-- Section 2: Rank-`k` Tensor Frobenius Inner Product
-- ============================================================================

/-- Frobenius inner product on rank-`k` tensors `(Fin k → Fin d) → R`. -/
def frob {R : Type} (C : CRing R) (d : Nat) :
    (k : Nat) → ((Fin k → Fin d) → R) → ((Fin k → Fin d) → R) → R
  | 0, A, B => C.mul (A Fin.elim0) (B Fin.elim0)
  | k + 1, A, B =>
      C.fSum (fun a : Fin d => frob C d k (fun g => A (fCons a g)) (fun g => B (fCons a g)))

theorem frob_congr {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (A1 A2 B1 B2 : (Fin k → Fin d) → R),
      (∀ f, A1 f = A2 f) → (∀ f, B1 f = B2 f) →
      frob C d k A1 B1 = frob C d k A2 B2
  | 0, _, _, _, _, hA, hB => by simp [frob, hA, hB]
  | k + 1, _, _, _, _, hA, hB => by
      simp only [frob]
      exact C.fSum_congr _ _ (fun a => frob_congr C d k _ _ _ _ (fun g => hA _) (fun g => hB _))

theorem frob_comm {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (A B : (Fin k → Fin d) → R), frob C d k A B = frob C d k B A
  | 0, A, B => C.mul_comm _ _
  | k + 1, A, B => by
      simp only [frob]
      exact C.fSum_congr _ _ (fun a => frob_comm C d k _ _)

theorem frob_add_left {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (A1 A2 B : (Fin k → Fin d) → R),
      frob C d k (fun f => C.add (A1 f) (A2 f)) B = C.add (frob C d k A1 B) (frob C d k A2 B)
  | 0, _, _, _ => C.right_distrib _ _ _
  | k + 1, A1, A2, B => by
      simp only [frob]
      rw [C.fSum_congr _ _ (fun a => frob_add_left C d k _ _ _), C.fSum_add]

theorem frob_add_right {R : Type} (C : CRing R) (d : Nat) (k : Nat)
    (A B1 B2 : (Fin k → Fin d) → R) :
    frob C d k A (fun f => C.add (B1 f) (B2 f)) = C.add (frob C d k A B1) (frob C d k A B2) := by
  rw [frob_comm, frob_add_left, frob_comm C d k B1 A, frob_comm C d k B2 A]

theorem frob_sub_left {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (A1 A2 B : (Fin k → Fin d) → R),
      frob C d k (fun f => C.sub (A1 f) (A2 f)) B = C.sub (frob C d k A1 B) (frob C d k A2 B)
  | 0, _, _, _ => C.sub_mul _ _ _
  | k + 1, _, _, _ => by
      simp only [frob]
      rw [C.fSum_congr _ _ (fun a => frob_sub_left C d k _ _ _), C.fSum_sub]

theorem frob_sub_right {R : Type} (C : CRing R) (d : Nat) (k : Nat)
    (A B1 B2 : (Fin k → Fin d) → R) :
    frob C d k A (fun f => C.sub (B1 f) (B2 f)) = C.sub (frob C d k A B1) (frob C d k A B2) := by
  rw [frob_comm, frob_sub_left, frob_comm C d k B1 A, frob_comm C d k B2 A]

theorem frob_rNMul_left {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (m : Nat) (A B : (Fin k → Fin d) → R),
      frob C d k (fun f => C.rNMul m (A f)) B = C.rNMul m (frob C d k A B)
  | 0, m, _, _ => C.rNMul_mul_assoc m _ _
  | k + 1, m, _, _ => by
      simp only [frob]
      rw [C.fSum_congr _ _ (fun a => frob_rNMul_left C d k m _ _), C.fSum_rNMul]

theorem frob_rNMul_right {R : Type} (C : CRing R) (d : Nat) (k m : Nat)
    (A B : (Fin k → Fin d) → R) :
    frob C d k A (fun f => C.rNMul m (B f)) = C.rNMul m (frob C d k A B) := by
  rw [frob_comm, frob_rNMul_left, frob_comm]

theorem frob_zero_left {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (B : (Fin k → Fin d) → R), frob C d k (fun _ => C.zero) B = C.zero
  | 0, _ => C.zero_mul _
  | k + 1, _ => by
      simp only [frob]
      rw [C.fSum_congr _ (fun _ => C.zero) (fun _ => frob_zero_left C d k _), C.fSum_zero]

theorem frob_zero_right {R : Type} (C : CRing R) (d : Nat) (k : Nat) (A : (Fin k → Fin d) → R) :
    frob C d k A (fun _ => C.zero) = C.zero := by
  rw [frob_comm]; exact frob_zero_left C d k A

theorem frob_fSum_left {R : Type} (C : CRing R) (d : Nat) {n : Nat} (k : Nat)
    (A : Fin n → (Fin k → Fin d) → R) (B : (Fin k → Fin d) → R) :
    frob C d k (fun f => C.fSum (fun i => A i f)) B =
    C.fSum (fun i => frob C d k (A i) B) := by
  induction n with
  | zero =>
    simp only [CRing.fSum]
    exact frob_zero_left C d k B
  | succ n ih =>
    simp only [CRing.fSum]
    rw [frob_add_left, ih (fun i => A i.succ)]

theorem frob_fSum_right {R : Type} (C : CRing R) (d : Nat) {n : Nat} (k : Nat)
    (A : (Fin k → Fin d) → R) (B : Fin n → (Fin k → Fin d) → R) :
    frob C d k A (fun f => C.fSum (fun i => B i f)) =
    C.fSum (fun i => frob C d k A (B i)) := by
  rw [frob_comm, frob_fSum_left]
  exact C.fSum_congr _ _ (fun i => frob_comm C d k (B i) A)

theorem frob_mul_left_const {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (c : R) (A B : (Fin k → Fin d) → R),
      frob C d k (fun f => C.mul c (A f)) B = C.mul c (frob C d k A B)
  | 0, _, _, _ => C.mul_assoc _ _ _
  | k + 1, c, _, _ => by
      simp only [frob]
      rw [C.fSum_congr _ _ (fun a => frob_mul_left_const C d k c _ _), C.fSum_mul_left]

theorem frob_self_nonneg {R : Type} (O : ORing R) (d : Nat) :
    ∀ (k : Nat) (A : (Fin k → Fin d) → R), O.le O.zero (frob O.toCRing d k A A)
  | 0, _ => O.sq_nonneg _
  | k + 1, _ => O.fSum_nonneg _ (fun _ => frob_self_nonneg O d k _)

theorem frob_rSumL_left {R : Type} {α : Type} (C : CRing R) (d k : Nat)
    (T : α → (Fin k → Fin d) → R) (B : (Fin k → Fin d) → R) (L : List α) :
    frob C d k (fun f => C.rSumL (fun x => T x f) L) B =
    C.rSumL (fun x => frob C d k (T x) B) L := by
  induction L with
  | nil => exact frob_zero_left C d k B
  | cons x xs ih =>
    simp only [CRing.rSumL]
    rw [frob_add_left, ih]

theorem frob_rSumL_right {R : Type} {α : Type} (C : CRing R) (d k : Nat)
    (A : (Fin k → Fin d) → R) (T : α → (Fin k → Fin d) → R) (L : List α) :
    frob C d k A (fun f => C.rSumL (fun x => T x f) L) =
    C.rSumL (fun x => frob C d k A (T x)) L := by
  rw [frob_comm, frob_rSumL_left]
  exact C.rSumL_congr _ _ L (fun x _ => frob_comm C d k (T x) A)

/-- Double sum of a Frobenius kernel `⟨T x, T y⟩` is nonnegative over every `ORing R`. -/
theorem frob_double_sum_nonneg {R : Type} {α : Type} (O : ORing R) (d k : Nat)
    (T : α → (Fin k → Fin d) → R) (L : List α) :
    O.le O.zero (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => frob O.toCRing d k (T x) (T y)) L) L) := by
  let S : (Fin k → Fin d) → R := fun f => O.toCRing.rSumL (fun x => T x f) L
  have heq : frob O.toCRing d k S S =
      O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => frob O.toCRing d k (T x) (T y)) L) L := by
    rw [frob_rSumL_left]
    exact O.toCRing.rSumL_congr _ _ L (fun x _ => frob_rSumL_right O.toCRing d k (T x) T L)
  rw [← heq]
  exact frob_self_nonneg O d k S

/-- Reindex the Frobenius sum by pulling out coordinate `r : Fin (k + 1)` first. -/
theorem frob_insAt {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (r : Fin (k + 1)) (A B : (Fin (k + 1) → Fin d) → R),
      frob C d (k + 1) A B =
      C.fSum (fun a : Fin d => frob C d k (fun g => A (insAt r a g)) (fun g => B (insAt r a g)))
  | 0, r, A, B => by
      have hr : r = 0 := Fin.ext (by omega)
      subst hr
      simp only [frob]
      exact C.fSum_congr _ _ (fun a => by rw [insAt_zero])
  | k + 1, r, A, B => by
      refine Fin.cases ?_ ?_ r
      · simp only [frob]
        exact C.fSum_congr _ _ (fun a => frob_congr C d (k + 1)
          (fun g => A (fCons a g)) (fun g => A (insAt 0 a g))
          (fun g => B (fCons a g)) (fun g => B (insAt 0 a g))
          (fun g => congrArg A (insAt_zero a g).symm)
          (fun g => congrArg B (insAt_zero a g).symm))
      · intro r'
        show C.fSum (fun b : Fin d => frob C d (k + 1) (fun g => A (fCons b g)) (fun g => B (fCons b g))) = _
        have hstep : ∀ b : Fin d,
            frob C d (k + 1) (fun g => A (fCons b g)) (fun g => B (fCons b g)) =
            C.fSum (fun a : Fin d =>
              frob C d k (fun g => A (fCons b (insAt r' a g))) (fun g => B (fCons b (insAt r' a g)))) :=
          fun b => frob_insAt C d k r' (fun g => A (fCons b g)) (fun g => B (fCons b g))
        rw [C.fSum_congr _ _ hstep, C.fSum_comm]
        exact C.fSum_congr _ _ (fun a => by
          show C.fSum (fun b : Fin d =>
                frob C d k (fun g => A (fCons b (insAt r' a g))) (fun g => B (fCons b (insAt r' a g)))) =
               C.fSum (fun b : Fin d =>
                frob C d k (fun g => A (insAt r'.succ a (fCons b g))) (fun g => B (insAt r'.succ a (fCons b g))))
          exact C.fSum_congr _ _ (fun b => frob_congr C d k _ _ _ _
            (fun g => by rw [insAt_succ_fCons]) (fun g => by rw [insAt_succ_fCons])))

-- ============================================================================
-- Section 3: 3-Term Traceless Harmonic Tensor Recurrence and Integer Gegenbauer `gegenQ`
-- ============================================================================

/-- Kronecker delta `δ_{a,b}` in `C`. -/
def kron {R : Type} (C : CRing R) {d : Nat} (a b : Fin d) : R :=
  if a = b then C.one else C.zero

/-- Radial contraction eigenvalue `R(d, k)`: `R(d, 1) = 1`, `R(d, m+2) = (m+2) * (d + m - 1)`. -/
def radCoeff (d : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => (m + 2) * (d + m - 1)

/-- Leading recurrence coefficient `A(d, k) = d + 2*(k - 2)` for `k ≥ 2`. -/
def aCoeff (d : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => d + 2 * m

/-- Cumulative positivity scaling `alphaCoeff d k = ∏_{m=2}^k m * (d + 2*(m - 2))`. -/
def alphaCoeff (d : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => (m + 2) * (d + 2 * m) * alphaCoeff d (m + 1)

theorem alphaCoeff_pos (d : Nat) (hd : 2 ≤ d) : ∀ k, 0 < alphaCoeff d k
  | 0 => Nat.zero_lt_one
  | 1 => Nat.zero_lt_one
  | m + 2 => by
      unfold alphaCoeff
      have h1 : 0 < m + 2 := Nat.succ_pos _
      have h2 : 0 < d + 2 * m := by omega
      have h3 : 0 < alphaCoeff d (m + 1) := alphaCoeff_pos d hd (m + 1)
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

/-- Symmetric traceless harmonic tensor `H_k(x) : (Fin k → Fin d) → R` defined by the 3-term recurrence. -/
def harmTensor {R : Type} (C : CRing R) (d : Nat) :
    (k : Nat) → (Fin d → R) → ((Fin k → Fin d) → R)
  | 0, _, _ => C.one
  | 1, x, f => x (f 0)
  | m + 2, x, f =>
      let t1 := C.rNMul (d + 2 * m)
        (C.fSum (fun r : Fin (m + 2) => C.mul (x (f r)) (harmTensor C d (m + 1) x (delAt r f))))
      let t2 := C.rNMul (radCoeff d (m + 1))
        (C.fSum (fun p : Fin (m + 2) =>
          C.fSum (fun q : Fin (m + 1) =>
            C.mul (kron C (f p) (f ((finSuccAbove p) q)))
                  (harmTensor C d m x (delAt q (delAt p f))))))
      C.sub t1 t2

/-- Integer-scaled Gegenbauer polynomial `Q_k^{(d)}(t)` matching `frob(H_k(x), y^{⊗ k})`. -/
def gegenQ {R : Type} (C : CRing R) (d : Nat) : Nat → R → R
  | 0, _ => C.one
  | 1, t => t
  | m + 2, t =>
      C.sub (C.rNMul ((m + 2) * (d + 2 * m)) (C.mul t (gegenQ C d (m + 1) t)))
            (C.rNMul ((m + 2) * (m + 1) * radCoeff d (m + 1)) (gegenQ C d m t))

/-- Coefficient-list (`UPoly`) version of `gegenQ d k` for kernel-checked polynomial identities. -/
def gegenQPoly (d : Nat) : Nat → UPoly
  | 0 => [1]
  | 1 => [0, 1]
  | m + 2 =>
      UPoly.sub
        (UPoly.scale (((m + 2) * (d + 2 * m) : Nat) : Int) (0 :: gegenQPoly d (m + 1)))
        (UPoly.scale (((m + 2) * (m + 1) * radCoeff d (m + 1) : Nat) : Int) (gegenQPoly d m))

theorem eval_gegenQPoly {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (t : R), UPoly.eval C (gegenQPoly d k) t = gegenQ C d k t
  | 0, _ => by simp [gegenQPoly, gegenQ, UPoly.eval, C.ofInt_one, C.mul_zero, C.add_zero]
  | 1, t => by simp [gegenQPoly, gegenQ, UPoly.eval, C.ofInt_zero, C.ofInt_one, C.mul_zero, C.add_zero, C.zero_add, C.mul_one]
  | m + 2, t => by
      simp only [gegenQPoly, gegenQ, UPoly.eval_sub, UPoly.eval_scale, UPoly.eval,
                 C.ofInt_zero, C.zero_add, C.rZMul_ofNat]
      rw [eval_gegenQPoly C d (m + 1) t, eval_gegenQPoly C d m t]

/-- Rank-`k` tensor power `y^{⊗ k}(f) = ∏_{i : Fin k} y_{f(i)}`. -/
def tensorPow {R : Type} (C : CRing R) (d : Nat) :
    (k : Nat) → (Fin d → R) → ((Fin k → Fin d) → R)
  | 0, _, _ => C.one
  | k + 1, y, f => C.mul (y (f 0)) (tensorPow C d k y (delAt 0 f))

theorem tensorPow_insAt {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (r : Fin (k + 1)) (y : Fin d → R) (a : Fin d) (g : Fin k → Fin d),
      tensorPow C d (k + 1) y (insAt r a g) = C.mul (y a) (tensorPow C d k y g)
  | 0, r, y, a, g => by
      have hr : r = 0 := Fin.ext (by omega)
      subst hr
      simp [tensorPow, insAt_zero, fCons_zero]
  | k + 1, r, y, a, g => by
      refine Fin.cases ?_ ?_ r
      · simp [tensorPow, insAt_zero, fCons_zero, delAt_zero_fCons]
      · intro r'
        have h0 : insAt r'.succ a g 0 = g 0 := by
          unfold insAt; simp
        have hd : delAt 0 (insAt r'.succ a g) = insAt r' a (delAt 0 g) := by
          have hg : g = fCons (g 0) (delAt 0 g) := by
            funext i; refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; simp [fCons, delAt, finSuccAbove_zero]
          have h1 := congrArg (fun u => delAt 0 (insAt r'.succ a u)) hg
          rw [insAt_succ_fCons, delAt_zero_fCons] at h1
          exact h1
        show C.mul (y (insAt r'.succ a g 0)) (tensorPow C d (k + 1) y (delAt 0 (insAt r'.succ a g))) =
             C.mul (y a) (C.mul (y (g 0)) (tensorPow C d k y (delAt 0 g)))
        rw [h0, hd, tensorPow_insAt C d k r' y a (delAt 0 g)]
        rw [← C.mul_assoc, C.mul_comm (y (g 0)) (y a), C.mul_assoc]

-- ============================================================================
-- Section 4: Simultaneous Induction — Symmetry, Radial Contraction, Tracelessness
-- ============================================================================

/-- Symmetry predicate for rank-`k` tensors. -/
def IsSymm {R : Type} {d k : Nat} (T : (Fin k → Fin d) → R) : Prop :=
  ∀ (σ : FinPerm k) (f : Fin k → Fin d), T (fun i => f (σ.toFun i)) = T f

/-- Symmetry of `harmTensor C d k x` for ALL `k` (needs no unit-norm assumption). -/
theorem harmTensor_symm {R : Type} (C : CRing R) (d : Nat) (x : Fin d → R) :
    ∀ k : Nat, IsSymm (harmTensor C d k x)
  | 0 => fun _ _ => rfl
  | 1 => fun σ f => by
      have h0 : σ.toFun 0 = 0 := Fin.ext (by omega)
      simp [harmTensor, h0]
  | m + 2 => by
      intro σ f
      have ih1 := harmTensor_symm C d x (m + 1)
      have ih0 := harmTensor_symm C d x m
      have h1 : C.fSum (fun r : Fin (m + 2) =>
            C.mul (x (f (σ.toFun r))) (harmTensor C d (m + 1) x (delAt r (fun i => f (σ.toFun i))))) =
          C.fSum (fun r : Fin (m + 2) =>
            C.mul (x (f r)) (harmTensor C d (m + 1) x (delAt r f))) := by
        have hpt : ∀ r : Fin (m + 2),
            C.mul (x (f (σ.toFun r))) (harmTensor C d (m + 1) x (delAt r (fun i => f (σ.toFun i)))) =
            C.mul (x (f (σ.toFun r))) (harmTensor C d (m + 1) x (delAt (σ.toFun r) f)) := by
          intro r
          congr 1
          have hdel : delAt r (fun i => f (σ.toFun i)) =
              fun i => delAt (σ.toFun r) f ((delPerm σ r).toFun i) := by
            funext i
            unfold delAt
            rw [succAbove_delPerm σ r i]
          rw [hdel]
          exact ih1 (delPerm σ r) (delAt (σ.toFun r) f)
        rw [C.fSum_congr _ _ hpt]
        exact fSum_perm C σ (fun r => C.mul (x (f r)) (harmTensor C d (m + 1) x (delAt r f)))
      have h2 : C.fSum (fun p : Fin (m + 2) =>
            C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (f (σ.toFun p)) (f (σ.toFun ((finSuccAbove p) q))))
                    (harmTensor C d m x (delAt q (delAt p (fun i => f (σ.toFun i))))))) =
          C.fSum (fun p : Fin (m + 2) =>
            C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (f p) (f ((finSuccAbove p) q)))
                    (harmTensor C d m x (delAt q (delAt p f))))) := by
        have hptp : ∀ p : Fin (m + 2),
            C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (f (σ.toFun p)) (f (σ.toFun ((finSuccAbove p) q))))
                    (harmTensor C d m x (delAt q (delAt p (fun i => f (σ.toFun i)))))) =
            C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (f (σ.toFun p)) (f ((finSuccAbove (σ.toFun p)) q)))
                    (harmTensor C d m x (delAt q (delAt (σ.toFun p) f)))) := by
          intro p
          let τ := delPerm σ p
          have hinner : ∀ q : Fin (m + 1),
              C.mul (kron C (f (σ.toFun p)) (f (σ.toFun ((finSuccAbove p) q))))
                    (harmTensor C d m x (delAt q (delAt p (fun i => f (σ.toFun i))))) =
              C.mul (kron C (f (σ.toFun p)) (f ((finSuccAbove (σ.toFun p)) (τ.toFun q))))
                    (harmTensor C d m x (delAt (τ.toFun q) (delAt (σ.toFun p) f))) := by
            intro q
            rw [← succAbove_delPerm σ p q]
            congr 1
            have hdel2 : delAt q (delAt p (fun i => f (σ.toFun i))) =
                fun i => delAt (τ.toFun q) (delAt (σ.toFun p) f) ((delPerm τ q).toFun i) := by
              funext i
              unfold delAt
              rw [succAbove_delPerm τ q i, succAbove_delPerm σ p ((finSuccAbove q) i)]
            rw [hdel2]
            exact ih0 (delPerm τ q) (delAt (τ.toFun q) (delAt (σ.toFun p) f))
          rw [C.fSum_congr _ _ hinner]
          exact fSum_perm C τ (fun q =>
            C.mul (kron C (f (σ.toFun p)) (f ((finSuccAbove (σ.toFun p)) q)))
                  (harmTensor C d m x (delAt q (delAt (σ.toFun p) f))))
        rw [C.fSum_congr _ _ hptp]
        exact fSum_perm C σ (fun p =>
          C.fSum (fun q : Fin (m + 1) =>
            C.mul (kron C (f p) (f ((finSuccAbove p) q)))
                  (harmTensor C d m x (delAt q (delAt p f)))))
      unfold harmTensor
      rw [h1, h2]

/-- Helper: double deletion at `(0, q)` on `fCons a g` simplifies cleanly. -/
theorem delAt_zero_fCons_double {α : Type} {k : Nat} (q : Fin (k + 1)) (a : α) (g : Fin (k + 1) → α) :
    delAt q (delAt 0 (fCons a g)) = delAt q g := by
  rw [delAt_zero_fCons]

/-- Helper: `(p.succ).succAbove 0 = 0` and double deletion at `(p.succ, 0)`. -/
theorem delAt_zero_delAt_succ_fCons {α : Type} {k : Nat} (p : Fin (k + 1)) (a : α) (g : Fin (k + 1) → α) :
    delAt 0 (delAt p.succ (fCons a g)) = delAt p g := by
  rw [delAt_succ_fCons, delAt_zero_fCons]

/-- Helper: double deletion at `(p.succ, q.succ)` on `fCons a g`. -/
theorem delAt_succ_delAt_succ_fCons {α : Type} {k : Nat} (p : Fin (k + 2)) (q : Fin (k + 1)) (a : α)
    (g : Fin (k + 2) → α) :
    delAt q.succ (delAt p.succ (fCons a g)) = fCons a (delAt q (delAt p g)) := by
  rw [delAt_succ_fCons, delAt_succ_fCons]

/-- Helper: `(finSuccAbove p.succ) 0 = 0`. -/
theorem succAbove_succ_zero {k : Nat} (p : Fin (k + 1)) :
    (finSuccAbove p.succ) 0 = 0 := by
  apply Fin.ext; simp [finSuccAbove]

/-- Helper: `(finSuccAbove p.succ) q.succ = ((finSuccAbove p) q).succ`. -/
theorem succAbove_succ_succ {k : Nat} (p : Fin (k + 1)) (q : Fin k) :
    (finSuccAbove p.succ) q.succ = ((finSuccAbove p) q).succ := by
  apply Fin.ext
  simp only [finSuccAbove, Fin.val_succ]
  by_cases h : q.castSucc < p
  · simp [h]
  · simp [h]

/-- Radial contraction of `harmTensor C d (k + 1) x` for any unit vector `x` (`d ≥ 2`). -/
theorem harmTensor_radial {R : Type} (C : CRing R) (d : Nat) (hd : 2 ≤ d)
    (x : Fin d → R) (hx : C.dot d x x = C.one) :
    ∀ (k : Nat) (g : Fin k → Fin d),
      C.fSum (fun a : Fin d => C.mul (x a) (harmTensor C d (k + 1) x (fCons a g))) =
      C.rNMul (radCoeff d (k + 1)) (harmTensor C d k x g)
  | 0, g => by
      simp only [harmTensor, fCons_zero, radCoeff, C.rNMul_one]
      exact hx
  | 1, g => by
      -- k = 1, so k + 1 = 2
      have hterm : ∀ a : Fin d,
          C.mul (x a) (harmTensor C d 2 x (fCons a g)) =
          C.sub
            (C.rNMul d (C.add (C.mul (C.mul (x a) (x a)) (x (g 0)))
                              (C.mul (C.mul (x a) (x a)) (x (g 0)))))
            (C.add (C.mul (x a) (kron C a (g 0))) (C.mul (x a) (kron C (g 0) a))) := by
        intro a
        have hsa0 : (finSuccAbove (0 : Fin 2)) 0 = (0 : Fin 1).succ := finSuccAbove_zero 0
        have hsa1 : (finSuccAbove (0 : Fin 1).succ) 0 = 0 := succAbove_succ_zero (0 : Fin 1)
        have hs1 : C.fSum (fun r : Fin 2 => C.mul (x (fCons a g r)) (harmTensor C d 1 x (delAt r (fCons a g)))) =
            C.add (C.mul (x a) (x (g 0))) (C.mul (x (g 0)) (x a)) := by
          simp only [CRing.fSum, C.add_zero, harmTensor, delAt, hsa0, hsa1, fCons_zero, fCons_succ]
        have hs2 : C.fSum (fun p : Fin 2 =>
            C.fSum (fun q : Fin 1 => C.mul (kron C (fCons a g p) (fCons a g ((finSuccAbove p) q))) (harmTensor C d 0 x (delAt q (delAt p (fCons a g)))))) =
            C.add (kron C a (g 0)) (kron C (g 0) a) := by
          simp only [CRing.fSum, C.add_zero, harmTensor, C.mul_one, hsa0, hsa1, fCons_zero, fCons_succ]
        have hH2 : harmTensor C d 2 x (fCons a g) =
            C.sub (C.rNMul d (C.fSum (fun r : Fin 2 => C.mul (x (fCons a g r)) (harmTensor C d 1 x (delAt r (fCons a g))))))
                  (C.rNMul 1 (C.fSum (fun p : Fin 2 => C.fSum (fun q : Fin 1 =>
                    C.mul (kron C (fCons a g p) (fCons a g ((finSuccAbove p) q))) (harmTensor C d 0 x (delAt q (delAt p (fCons a g)))))))) := rfl
        rw [hH2, C.rNMul_one, hs1, hs2, C.mul_sub, C.rNMul_mul_assoc_right, C.left_distrib, C.left_distrib,
            C.mul_comm (x (g 0)) (x a), ← C.mul_assoc]
      rw [C.fSum_congr _ _ hterm, C.fSum_sub, C.fSum_rNMul, C.fSum_add, C.fSum_add]
      have hdot : C.fSum (fun a : Fin d => C.mul (C.mul (x a) (x a)) (x (g 0))) = x (g 0) := by
        rw [C.fSum_mul_right]; change C.mul (C.dot d x x) (x (g 0)) = x (g 0)
        rw [hx, C.one_mul]
      have hk1 : C.fSum (fun a : Fin d => C.mul (x a) (kron C a (g 0))) = x (g 0) := by
        have hk : ∀ a : Fin d, C.mul (x a) (kron C a (g 0)) = if a = g 0 then x (g 0) else C.zero := by
          intro a; unfold kron
          by_cases h : a = g 0
          · subst h; simp [C.mul_one]
          · simp [h, C.mul_zero]
        rw [C.fSum_congr _ _ hk, C.fSum_single]
      have hk2 : C.fSum (fun a : Fin d => C.mul (x a) (kron C (g 0) a)) = x (g 0) := by
        have hk : ∀ a : Fin d, C.mul (x a) (kron C (g 0) a) = if g 0 = a then x (g 0) else C.zero := by
          intro a; unfold kron
          by_cases h : g 0 = a
          · subst h; simp [C.mul_one]
          · simp [h, C.mul_zero]
        rw [C.fSum_congr _ _ hk, C.fSum_single_sym]
      rw [hdot, hk1, hk2]
      -- LHS = d • (x(g 0) + x(g 0)) - (x(g 0) + x(g 0)) = (2*(d - 1)) • x(g 0)
      have h2x : C.add (x (g 0)) (x (g 0)) = C.rNMul 2 (x (g 0)) := by
        show C.add (x (g 0)) (x (g 0)) = C.add (C.add C.zero (x (g 0))) (x (g 0))
        rw [C.zero_add]
      rw [h2x, ← C.rNMul_mul_left]
      have hd1 : d * 2 = 2 * (d - 1) + 2 := by omega
      rw [hd1, C.rNMul_add_left]
      unfold CRing.sub
      rw [C.add_assoc, C.add_neg, C.add_zero]
      show C.rNMul (2 * (d - 1)) (x (g 0)) = C.rNMul (2 * (d + 0 - 1)) (x (g 0))
      rw [Nat.add_zero]
  | m + 2, g => by
      -- k = m + 2, so k + 1 = m + 3
      have ih1 := harmTensor_radial C d hd x hx (m + 1)
      have ih0 := harmTensor_radial C d hd x hx m
      -- Expand harmTensor C d (m + 3) x (fCons a g)
      have hexp : ∀ a : Fin d,
          C.mul (x a) (harmTensor C d (m + 3) x (fCons a g)) =
          C.sub
            (C.rNMul (d + 2 * (m + 1)) (C.add
              (C.mul (C.mul (x a) (x a)) (harmTensor C d (m + 2) x g))
              (C.fSum (fun r : Fin (m + 2) =>
                C.mul (x (g r)) (C.mul (x a) (harmTensor C d (m + 2) x (fCons a (delAt r g))))))))
            (C.rNMul (radCoeff d (m + 2)) (C.add
              (C.fSum (fun q : Fin (m + 2) =>
                C.mul (C.mul (x a) (kron C a (g q))) (harmTensor C d (m + 1) x (delAt q g))))
              (C.fSum (fun p : Fin (m + 2) => C.add
                (C.mul (C.mul (x a) (kron C (g p) a)) (harmTensor C d (m + 1) x (delAt p g)))
                (C.fSum (fun q : Fin (m + 1) =>
                  C.mul (kron C (g p) (g ((finSuccAbove p) q)))
                        (C.mul (x a) (harmTensor C d (m + 1) x (fCons a (delAt q (delAt p g))))))))))) := by
        intro a
        have hH : harmTensor C d (m + 3) x (fCons a g) =
            C.sub (C.rNMul (d + 2 * (m + 1))
                    (C.fSum (fun r : Fin (m + 3) => C.mul (x (fCons a g r)) (harmTensor C d (m + 2) x (delAt r (fCons a g))))))
                  (C.rNMul (radCoeff d (m + 2))
                    (C.fSum (fun p : Fin (m + 3) => C.fSum (fun q : Fin (m + 2) =>
                      C.mul (kron C (fCons a g p) (fCons a g ((finSuccAbove p) q)))
                            (harmTensor C d (m + 1) x (delAt q (delAt p (fCons a g)))))))) := rfl
        rw [hH, C.mul_sub, C.rNMul_mul_assoc_right, C.rNMul_mul_assoc_right]
        congr 1
        · congr 1
          show C.mul (x a) (C.add
            (C.mul (x (fCons a g 0)) (harmTensor C d (m + 2) x (delAt 0 (fCons a g))))
            (C.fSum (fun r : Fin (m + 2) =>
              C.mul (x (fCons a g r.succ)) (harmTensor C d (m + 2) x (delAt r.succ (fCons a g)))))) = _
          rw [fCons_zero, delAt_zero_fCons, C.left_distrib, ← C.mul_assoc]
          congr 1
          rw [← C.fSum_mul_left]
          exact C.fSum_congr _ _ (fun r => by
            rw [fCons_succ, delAt_succ_fCons, ← C.mul_assoc, C.mul_comm (x a) (x (g r)), C.mul_assoc])
        · congr 1
          -- Split outer sum over p : Fin (m + 3) into p = 0 and p = p'.succ
          show C.mul (x a) (C.add
            (C.fSum (fun q : Fin (m + 2) =>
              C.mul (kron C (fCons a g 0) (fCons a g ((finSuccAbove (0 : Fin (m + 3))) q)))
                    (harmTensor C d (m + 1) x (delAt q (delAt 0 (fCons a g))))))
            (C.fSum (fun p : Fin (m + 2) =>
              C.fSum (fun q : Fin (m + 2) =>
                C.mul (kron C (fCons a g p.succ) (fCons a g ((finSuccAbove p.succ) q)))
                      (harmTensor C d (m + 1) x (delAt q (delAt p.succ (fCons a g)))))))) = _
          rw [C.left_distrib]
          congr 1
          · rw [← C.fSum_mul_left]
            exact C.fSum_congr _ _ (fun q => by
              rw [finSuccAbove_zero q, fCons_zero, fCons_succ, delAt_zero_fCons, ← C.mul_assoc])
          · rw [← C.fSum_mul_left]
            exact C.fSum_congr _ _ (fun p => by
              show C.mul (x a) (C.add
                (C.mul (kron C (fCons a g p.succ) (fCons a g ((finSuccAbove p.succ) 0)))
                       (harmTensor C d (m + 1) x (delAt 0 (delAt p.succ (fCons a g)))))
                (C.fSum (fun q : Fin (m + 1) =>
                  C.mul (kron C (fCons a g p.succ) (fCons a g ((finSuccAbove p.succ) q.succ)))
                        (harmTensor C d (m + 1) x (delAt q.succ (delAt p.succ (fCons a g))))))) = _
              rw [C.left_distrib]
              congr 1
              · rw [succAbove_succ_zero, fCons_zero, fCons_succ, delAt_zero_delAt_succ_fCons, ← C.mul_assoc]
              · rw [← C.fSum_mul_left]
                exact C.fSum_congr _ _ (fun q => by
                  rw [succAbove_succ_succ, fCons_succ, fCons_succ, delAt_succ_delAt_succ_fCons,
                      ← C.mul_assoc, C.mul_comm (x a), C.mul_assoc]))
      rw [C.fSum_congr _ _ hexp, C.fSum_sub, C.fSum_rNMul, C.fSum_rNMul, C.fSum_add, C.fSum_add]
      -- Evaluate each sum over a : Fin d.
      -- Term 1a: ∑_a x_a² H_{m+2}(g) = H_{m+2}(g)
      have ht1a : C.fSum (fun a : Fin d => C.mul (C.mul (x a) (x a)) (harmTensor C d (m + 2) x g)) =
          harmTensor C d (m + 2) x g := by
        rw [C.fSum_mul_right]; change C.mul (C.dot d x x) _ = _; rw [hx, C.one_mul]
      -- Term 1b: ∑_a ∑_r x(g r) x_a H_{m+2}(fCons a (delAt r g)) = R_{m+2} • ∑_r x(g r) H_{m+1}(delAt r g)
      let S1 : R := C.fSum (fun r : Fin (m + 2) => C.mul (x (g r)) (harmTensor C d (m + 1) x (delAt r g)))
      let S2 : R := C.fSum (fun p : Fin (m + 2) => C.fSum (fun q : Fin (m + 1) =>
        C.mul (kron C (g p) (g ((finSuccAbove p) q))) (harmTensor C d m x (delAt q (delAt p g)))))
      have ht1b : C.fSum (fun a : Fin d => C.fSum (fun r : Fin (m + 2) =>
            C.mul (x (g r)) (C.mul (x a) (harmTensor C d (m + 2) x (fCons a (delAt r g)))))) =
          C.rNMul (radCoeff d (m + 2)) S1 := by
        rw [C.fSum_comm]
        have hstep : ∀ r : Fin (m + 2),
            C.fSum (fun a : Fin d => C.mul (x (g r)) (C.mul (x a) (harmTensor C d (m + 2) x (fCons a (delAt r g))))) =
            C.rNMul (radCoeff d (m + 2)) (C.mul (x (g r)) (harmTensor C d (m + 1) x (delAt r g))) := by
          intro r
          rw [C.fSum_mul_left, ih1 (delAt r g), C.rNMul_mul_assoc_right]
        rw [C.fSum_congr _ _ hstep, C.fSum_rNMul]
      -- Term 2a: ∑_a ∑_q (x_a δ(a, g q)) H_{m+1}(delAt q g) = S1
      have ht2a : C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
            C.mul (C.mul (x a) (kron C a (g q))) (harmTensor C d (m + 1) x (delAt q g)))) = S1 := by
        rw [C.fSum_comm]
        exact C.fSum_congr _ _ (fun q => by
          rw [C.fSum_mul_right]
          congr 1
          have hk : ∀ a : Fin d, C.mul (x a) (kron C a (g q)) = if a = g q then x (g q) else C.zero := by
            intro a; unfold kron
            by_cases h : a = g q
            · subst h; simp [C.mul_one]
            · simp [h, C.mul_zero]
          rw [C.fSum_congr _ _ hk, C.fSum_single])
      -- Term 2b: ∑_a ∑_p ( (x_a δ(g p, a)) H_{m+1}(delAt p g) + ∑_q δ(g p, g((finSuccAbove p) q)) x_a H_{m+1}(fCons a ...) )
      --        = S1 + R_{m+1} • S2
      have ht2b : C.fSum (fun a : Fin d => C.fSum (fun p : Fin (m + 2) => C.add
            (C.mul (C.mul (x a) (kron C (g p) a)) (harmTensor C d (m + 1) x (delAt p g)))
            (C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (g p) (g ((finSuccAbove p) q)))
                    (C.mul (x a) (harmTensor C d (m + 1) x (fCons a (delAt q (delAt p g))))))))) =
          C.add S1 (C.rNMul (radCoeff d (m + 1)) S2) := by
        rw [C.fSum_comm]
        have hstep : ∀ p : Fin (m + 2),
            C.fSum (fun a : Fin d => C.add
              (C.mul (C.mul (x a) (kron C (g p) a)) (harmTensor C d (m + 1) x (delAt p g)))
              (C.fSum (fun q : Fin (m + 1) =>
                C.mul (kron C (g p) (g ((finSuccAbove p) q)))
                      (C.mul (x a) (harmTensor C d (m + 1) x (fCons a (delAt q (delAt p g)))))))) =
            C.add (C.mul (x (g p)) (harmTensor C d (m + 1) x (delAt p g)))
                  (C.rNMul (radCoeff d (m + 1)) (C.fSum (fun q : Fin (m + 1) =>
                    C.mul (kron C (g p) (g ((finSuccAbove p) q)))
                          (harmTensor C d m x (delAt q (delAt p g)))))) := by
          intro p
          rw [C.fSum_add]
          congr 1
          · rw [C.fSum_mul_right]
            congr 1
            have hk : ∀ a : Fin d, C.mul (x a) (kron C (g p) a) = if g p = a then x (g p) else C.zero := by
              intro a; unfold kron
              by_cases h : g p = a
              · subst h; simp [C.mul_one]
              · simp [h, C.mul_zero]
            rw [C.fSum_congr _ _ hk, C.fSum_single_sym]
          · rw [C.fSum_comm]
            have hq : ∀ q : Fin (m + 1),
                C.fSum (fun a : Fin d => C.mul (kron C (g p) (g ((finSuccAbove p) q)))
                  (C.mul (x a) (harmTensor C d (m + 1) x (fCons a (delAt q (delAt p g)))))) =
                C.rNMul (radCoeff d (m + 1))
                  (C.mul (kron C (g p) (g ((finSuccAbove p) q)))
                         (harmTensor C d m x (delAt q (delAt p g)))) := by
              intro q
              rw [C.fSum_mul_left, ih0 (delAt q (delAt p g)), C.rNMul_mul_assoc_right]
            rw [C.fSum_congr _ _ hq, C.fSum_rNMul]
        rw [C.fSum_congr _ _ hstep, C.fSum_add, C.fSum_rNMul]
      rw [ht1a, ht1b, ht2a, ht2b]
      -- Now simplify:
      -- (d + 2m + 2) • (H_{m+2}(g) + R_{m+2} • S1) - R_{m+2} • (S1 + (S1 + R_{m+1} • S2))
      -- = (d + 2m + 2) • H_{m+2}(g) + R_{m+2} • ((d + 2m) • S1 - R_{m+1} • S2)
      -- = (d + 2m + 2 + R_{m+2}) • H_{m+2}(g) = R_{m+3} • H_{m+2}(g).
      have hHdef : harmTensor C d (m + 2) x g = C.sub (C.rNMul (d + 2 * m) S1) (C.rNMul (radCoeff d (m + 1)) S2) := rfl
      have harith1 : d + 2 * (m + 1) = (d + 2 * m) + 2 := by omega
      have harith2 : radCoeff d (m + 3) = (d + 2 * (m + 1)) + radCoeff d (m + 2) := by
        simp only [radCoeff]
        have h1 : d + (m + 1) - 1 = d + m := by omega
        have h2 : d + m - 1 + 1 = d + m := by omega
        have h3 : (m + 2) * (d + m - 1) + (m + 2) = (m + 2) * (d + m) := by
          rw [← Nat.mul_add_one, h2]
        have h4 : (m + 3) * (d + m) = (m + 2) * (d + m) + (d + m) := Nat.succ_mul (m + 2) (d + m)
        rw [h1, h4]
        omega
      rw [C.rNMul_add_right, ← C.rNMul_mul_left,
          C.rNMul_add_right, C.rNMul_add_right]
      have hmul_split : (d + 2 * (m + 1)) * radCoeff d (m + 2) =
          radCoeff d (m + 2) * (d + 2 * m) + (radCoeff d (m + 2) + radCoeff d (m + 2)) := by
        rw [harith1, Nat.add_mul, Nat.mul_comm (d + 2 * m) (radCoeff d (m + 2)), Nat.two_mul (radCoeff d (m + 2))]
      have hY1Z1 : C.rNMul ((d + 2 * (m + 1)) * radCoeff d (m + 2)) S1 =
          C.add (C.rNMul (radCoeff d (m + 2)) (C.rNMul (d + 2 * m) S1))
                (C.add (C.rNMul (radCoeff d (m + 2)) S1) (C.rNMul (radCoeff d (m + 2)) S1)) := by
        rw [hmul_split, C.rNMul_add_left, C.rNMul_add_left, C.rNMul_mul_left]
      rw [hY1Z1]
      -- Cancel R_{m+2} • S1 + R_{m+2} • S1 against the negative terms.
      let X0 := C.rNMul (d + 2 * (m + 1)) (harmTensor C d (m + 2) x g)
      let Y1 := C.rNMul (radCoeff d (m + 2)) (C.rNMul (d + 2 * m) S1)
      let Z1 := C.add (C.rNMul (radCoeff d (m + 2)) S1) (C.rNMul (radCoeff d (m + 2)) S1)
      let Y2 := C.rNMul (radCoeff d (m + 2)) (C.rNMul (radCoeff d (m + 1)) S2)
      have hcancel :
          C.sub (C.add X0 (C.add Y1 Z1)) (C.add (C.rNMul (radCoeff d (m + 2)) S1)
                                               (C.add (C.rNMul (radCoeff d (m + 2)) S1) Y2)) =
          C.add X0 (C.sub Y1 Y2) := by
        have hassocZ : C.add (C.rNMul (radCoeff d (m + 2)) S1)
                             (C.add (C.rNMul (radCoeff d (m + 2)) S1) Y2) = C.add Z1 Y2 :=
          (C.add_assoc _ _ _).symm
        rw [hassocZ]
        unfold CRing.sub
        rw [C.neg_add_distrib]
        calc C.add (C.add X0 (C.add Y1 Z1)) (C.add (C.neg Z1) (C.neg Y2))
            = C.add X0 (C.add (C.add Y1 Z1) (C.add (C.neg Z1) (C.neg Y2))) := C.add_assoc _ _ _
          _ = C.add X0 (C.add Y1 (C.add Z1 (C.add (C.neg Z1) (C.neg Y2)))) := by rw [C.add_assoc Y1]
          _ = C.add X0 (C.add Y1 (C.add (C.add Z1 (C.neg Z1)) (C.neg Y2))) := by rw [← C.add_assoc Z1]
          _ = C.add X0 (C.add Y1 (C.neg Y2)) := by rw [C.add_neg, C.zero_add]
      change C.sub (C.add X0 (C.add Y1 Z1))
                   (C.add (C.rNMul (radCoeff d (m + 2)) S1)
                          (C.add (C.rNMul (radCoeff d (m + 2)) S1) Y2)) = _
      rw [hcancel]
      have hsubY : C.sub Y1 Y2 = C.rNMul (radCoeff d (m + 2)) (harmTensor C d (m + 2) x g) := by
        rw [hHdef, C.rNMul_sub_right]
      rw [hsubY, ← C.rNMul_add_left, ← harith2]

/-- Tracelessness of `harmTensor C d (m + 2) x` on indices `(0, 1)` for any unit vector `x` (`d ≥ 2`). -/
theorem harmTensor_traceless {R : Type} (C : CRing R) (d : Nat) (hd : 2 ≤ d)
    (x : Fin d → R) (hx : C.dot d x x = C.one) :
    ∀ (m : Nat) (g : Fin m → Fin d),
      C.fSum (fun a : Fin d => harmTensor C d (m + 2) x (fCons a (fCons a g))) = C.zero
  | 0, g => by
      have hterm : ∀ a : Fin d,
          harmTensor C d 2 x (fCons a (fCons a g)) =
          C.sub (C.rNMul d (C.add (C.mul (x a) (x a)) (C.mul (x a) (x a))))
                (C.add C.one C.one) := by
        intro a
        have hsa0 : (finSuccAbove (0 : Fin 2)) 0 = (0 : Fin 1).succ := finSuccAbove_zero 0
        have hsa1 : (finSuccAbove (0 : Fin 1).succ) 0 = 0 := succAbove_succ_zero (0 : Fin 1)
        have hs1 : C.fSum (fun r : Fin 2 =>
            C.mul (x (fCons a (fCons a g) r)) (harmTensor C d 1 x (delAt r (fCons a (fCons a g))))) =
            C.add (C.mul (x a) (x a)) (C.mul (x a) (x a)) := by
          simp only [CRing.fSum, C.add_zero, harmTensor, delAt, hsa0, hsa1, fCons_zero, fCons_succ]
        have hs2 : C.fSum (fun p : Fin 2 =>
            C.fSum (fun q : Fin 1 =>
              C.mul (kron C (fCons a (fCons a g) p) (fCons a (fCons a g) ((finSuccAbove p) q)))
                    (harmTensor C d 0 x (delAt q (delAt p (fCons a (fCons a g))))))) =
            C.add C.one C.one := by
          simp only [CRing.fSum, C.add_zero, harmTensor, C.mul_one, hsa0, hsa1, fCons_zero, fCons_succ, kron, ↓reduceIte]
        have hH2 : harmTensor C d 2 x (fCons a (fCons a g)) =
            C.sub (C.rNMul d (C.fSum (fun r : Fin 2 =>
                    C.mul (x (fCons a (fCons a g) r)) (harmTensor C d 1 x (delAt r (fCons a (fCons a g)))))))
                  (C.rNMul 1 (C.fSum (fun p : Fin 2 => C.fSum (fun q : Fin 1 =>
                    C.mul (kron C (fCons a (fCons a g) p) (fCons a (fCons a g) ((finSuccAbove p) q)))
                          (harmTensor C d 0 x (delAt q (delAt p (fCons a (fCons a g))))))))) := rfl
        rw [hH2, C.rNMul_one, hs1, hs2]
      rw [C.fSum_congr _ _ hterm, C.fSum_sub, C.fSum_rNMul, C.fSum_add, C.fSum_const]
      change C.sub (C.rNMul d (C.add (C.dot d x x) (C.dot d x x))) (C.rNMul d (C.add C.one C.one)) = C.zero
      rw [hx, C.sub_self]
  | m + 1, g => by
      have hrad := harmTensor_radial C d hd x hx (m + 1) g
      have hsym0 := harmTensor_symm C d x (m + 1)
      -- Expand harmTensor C d (m + 3) x (fCons a (fCons a g)) into t1 - t2
      unfold harmTensor
      rw [C.fSum_sub, C.fSum_rNMul, C.fSum_rNMul]
      -- Compute ∑_a (first sum over r : Fin (m + 3))
      have hS1 : C.fSum (fun a : Fin d => C.fSum (fun r : Fin (m + 3) =>
            C.mul (x (fCons a (fCons a g) r))
                  (harmTensor C d (m + 2) x (delAt r (fCons a (fCons a g)))))) =
          C.rNMul (2 * radCoeff d (m + 2)) (harmTensor C d (m + 1) x g) := by
        rw [C.fSum_comm]
        -- Split r : Fin (m + 3) into r = 0, r = 1, r = r'.succ.succ
        show C.add
          (C.fSum (fun a : Fin d => C.mul (x a) (harmTensor C d (m + 2) x (delAt 0 (fCons a (fCons a g))))))
          (C.add
            (C.fSum (fun a : Fin d => C.mul (x (fCons a (fCons a g) 1))
              (harmTensor C d (m + 2) x (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g))))))
            (C.fSum (fun r' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.mul (x (fCons a (fCons a g) r'.succ.succ))
                (harmTensor C d (m + 2) x (delAt r'.succ.succ (fCons a (fCons a g)))))))) = _
        -- r = 0 gives hrad
        have hr0 : C.fSum (fun a : Fin d => C.mul (x a) (harmTensor C d (m + 2) x (delAt 0 (fCons a (fCons a g))))) =
            C.rNMul (radCoeff d (m + 2)) (harmTensor C d (m + 1) x g) := by
          rw [C.fSum_congr _ _ (fun a => by rw [delAt_zero_fCons])]
          exact hrad
        -- r = 1 also gives hrad
        have hr1 : C.fSum (fun a : Fin d => C.mul (x (fCons a (fCons a g) 1))
              (harmTensor C d (m + 2) x (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g))))) =
            C.rNMul (radCoeff d (m + 2)) (harmTensor C d (m + 1) x g) := by
          have h1 : ∀ a : Fin d,
              C.mul (x (fCons a (fCons a g) 1))
                    (harmTensor C d (m + 2) x (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g)))) =
              C.mul (x a) (harmTensor C d (m + 2) x (fCons a g)) := by
            intro a
            rw [delAt_succ_fCons, delAt_zero_fCons]; rfl
          rw [C.fSum_congr _ _ h1]
          exact hrad
        -- r ≥ 2 gives 0 by IH tracelessness on m.
        have hr2 : C.fSum (fun r' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.mul (x (fCons a (fCons a g) r'.succ.succ))
                (harmTensor C d (m + 2) x (delAt r'.succ.succ (fCons a (fCons a g)))))) = C.zero := by
          have h0 : ∀ r' : Fin (m + 1),
              C.fSum (fun a : Fin d => C.mul (x (fCons a (fCons a g) r'.succ.succ))
                (harmTensor C d (m + 2) x (delAt r'.succ.succ (fCons a (fCons a g))))) = C.zero := by
            intro r'
            have hrew : ∀ a : Fin d,
                C.mul (x (fCons a (fCons a g) r'.succ.succ))
                      (harmTensor C d (m + 2) x (delAt r'.succ.succ (fCons a (fCons a g)))) =
                C.mul (x (g r')) (harmTensor C d (m + 2) x (fCons a (fCons a (delAt r' g)))) := by
              intro a
              rw [delAt_succ_fCons, delAt_succ_fCons]; rfl
            rw [C.fSum_congr _ _ hrew, C.fSum_mul_left, harmTensor_traceless C d hd x hx m (delAt r' g), C.mul_zero]
          rw [C.fSum_congr _ _ h0, C.fSum_zero]
        rw [hr0, hr1, hr2, C.add_zero]
        rw [Nat.two_mul, C.rNMul_add_left]
      -- Compute ∑_a (second sum over p, q)
      have hS2 : C.fSum (fun a : Fin d => C.fSum (fun p : Fin (m + 3) => C.fSum (fun q : Fin (m + 2) =>
            C.mul (kron C (fCons a (fCons a g) p) (fCons a (fCons a g) ((finSuccAbove p) q)))
                  (harmTensor C d (m + 1) x (delAt q (delAt p (fCons a (fCons a g)))))))) =
          C.rNMul (2 * (d + 2 * (m + 1))) (harmTensor C d (m + 1) x g) := by
        rw [C.fSum_comm]
        -- Helper: for any r' : Fin (m + 1), ∑_a δ(a, g r') H_{m+1}(fCons a (delAt r' g)) = H_{m+1}(g)
        have hdiag_g : ∀ r' : Fin (m + 1),
            C.fSum (fun a : Fin d => C.mul (kron C a (g r')) (harmTensor C d (m + 1) x (fCons a (delAt r' g)))) =
            harmTensor C d (m + 1) x g := by
          intro r'
          have hk : ∀ a : Fin d,
              C.mul (kron C a (g r')) (harmTensor C d (m + 1) x (fCons a (delAt r' g))) =
              if a = g r' then harmTensor C d (m + 1) x (fCons (g r') (delAt r' g)) else C.zero := by
            intro a; unfold kron
            by_cases h : a = g r'
            · subst h; simp [C.one_mul]
            · simp [h, C.zero_mul]
          rw [C.fSum_congr _ _ hk, C.fSum_single]
          have hperm : fCons (g r') (delAt r' g) = fun i => g ((moveToFront r').toFun i) := by
            funext i; refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl
          rw [hperm]
          exact hsym0 (moveToFront r') g
        have hdiag_g_sym : ∀ r' : Fin (m + 1),
            C.fSum (fun a : Fin d => C.mul (kron C (g r') a) (harmTensor C d (m + 1) x (fCons a (delAt r' g)))) =
            harmTensor C d (m + 1) x g := by
          intro r'
          have hsw : ∀ a : Fin d, kron C (g r') a = kron C a (g r') := by
            intro a; unfold kron
            by_cases h : g r' = a
            · subst h; simp
            · have h' : a ≠ g r' := Ne.symm h; simp [h, h']
          rw [C.fSum_congr _ _ (fun a => by rw [hsw a])]
          exact hdiag_g r'
        -- Split p : Fin (m + 3) into p = 0, p = 1, p = p'.succ.succ
        show C.add
          (C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
            C.mul (kron C (fCons a (fCons a g) 0) (fCons a (fCons a g) ((finSuccAbove (0 : Fin (m + 3))) q)))
                  (harmTensor C d (m + 1) x (delAt q (delAt 0 (fCons a (fCons a g))))))))
          (C.add
            (C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
              C.mul (kron C (fCons a (fCons a g) 1) (fCons a (fCons a g) ((finSuccAbove (1 : Fin (m + 3))) q)))
                    (harmTensor C d (m + 1) x (delAt q (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g))))))))
            (C.fSum (fun p' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
                C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q)))
                      (harmTensor C d (m + 1) x (delAt q (delAt p'.succ.succ (fCons a (fCons a g)))))))))) = _
        -- p = 0: q = 0 gives d • H_{m+1}(g), q = q'.succ gives (m+1) • H_{m+1}(g)
        have hp0 : C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
              C.mul (kron C (fCons a (fCons a g) 0) (fCons a (fCons a g) ((finSuccAbove (0 : Fin (m + 3))) q)))
                    (harmTensor C d (m + 1) x (delAt q (delAt 0 (fCons a (fCons a g))))))) =
            C.rNMul (d + (m + 1)) (harmTensor C d (m + 1) x g) := by
          rw [C.fSum_comm]
          have hq0 : C.fSum (fun a : Fin d => C.mul (kron C a a)
            (harmTensor C d (m + 1) x (delAt 0 (delAt 0 (fCons a (fCons a g)))))) =
            C.rNMul d (harmTensor C d (m + 1) x g) := by
            rw [C.fSum_congr _ (fun _ => harmTensor C d (m + 1) x g) (fun a => by
              rw [delAt_zero_fCons, delAt_zero_fCons]; simp [kron, C.one_mul]), C.fSum_const]
          have hq1 : C.fSum (fun q' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.mul (kron C a (g q'))
                (harmTensor C d (m + 1) x (delAt q'.succ (delAt 0 (fCons a (fCons a g))))))) =
              C.rNMul (m + 1) (harmTensor C d (m + 1) x g) := by
            rw [C.fSum_congr _ (fun _ => harmTensor C d (m + 1) x g) (fun q' => by
              rw [C.fSum_congr _ _ (fun a => by rw [delAt_zero_fCons, delAt_succ_fCons])]
              exact hdiag_g q'), C.fSum_const]
          have h00 : (finSuccAbove (0 : Fin (m + 3))) 0 = (0 : Fin (m + 2)).succ := finSuccAbove_zero 0
          have h0s : ∀ q' : Fin (m + 1), (finSuccAbove (0 : Fin (m + 3))) q'.succ = q'.succ.succ :=
            fun q' => finSuccAbove_zero q'.succ
          show C.add
            (C.fSum (fun a : Fin d => C.mul (kron C (fCons a (fCons a g) 0) (fCons a (fCons a g) ((finSuccAbove (0 : Fin (m + 3))) 0)))
              (harmTensor C d (m + 1) x (delAt 0 (delAt 0 (fCons a (fCons a g)))))))
            (C.fSum (fun q' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.mul (kron C (fCons a (fCons a g) 0) (fCons a (fCons a g) ((finSuccAbove (0 : Fin (m + 3))) q'.succ)))
                (harmTensor C d (m + 1) x (delAt q'.succ (delAt 0 (fCons a (fCons a g)))))))) = _
          have hl0 : C.fSum (fun a : Fin d => C.mul (kron C (fCons a (fCons a g) 0) (fCons a (fCons a g) ((finSuccAbove (0 : Fin (m + 3))) 0)))
              (harmTensor C d (m + 1) x (delAt 0 (delAt 0 (fCons a (fCons a g)))))) =
              C.rNMul d (harmTensor C d (m + 1) x g) := by
            rw [C.fSum_congr _ _ (fun a => by rw [h00])]; exact hq0
          have hl1 : C.fSum (fun q' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.mul (kron C (fCons a (fCons a g) 0) (fCons a (fCons a g) ((finSuccAbove (0 : Fin (m + 3))) q'.succ)))
                (harmTensor C d (m + 1) x (delAt q'.succ (delAt 0 (fCons a (fCons a g))))))) =
              C.rNMul (m + 1) (harmTensor C d (m + 1) x g) := by
            rw [C.fSum_congr _ _ (fun q' => C.fSum_congr _ _ (fun a => by rw [h0s q']))]; exact hq1
          rw [hl0, hl1, ← C.rNMul_add_left]
        -- p = 1: identical to p = 0.
        have hp1 : C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
              C.mul (kron C (fCons a (fCons a g) 1) (fCons a (fCons a g) ((finSuccAbove (1 : Fin (m + 3))) q)))
                    (harmTensor C d (m + 1) x (delAt q (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g))))))) =
            C.rNMul (d + (m + 1)) (harmTensor C d (m + 1) x g) := by
          rw [C.fSum_comm]
          have h10 : (finSuccAbove (1 : Fin (m + 3))) 0 = 0 := succAbove_succ_zero (0 : Fin (m + 2))
          have h1s : ∀ q' : Fin (m + 1), (finSuccAbove (1 : Fin (m + 3))) q'.succ = q'.succ.succ := by
            intro q'
            have h1eq : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := rfl
            rw [h1eq, succAbove_succ_succ (0 : Fin (m + 2)) q', finSuccAbove_zero]
          show C.add
            (C.fSum (fun a : Fin d => C.mul (kron C (fCons a (fCons a g) 1) (fCons a (fCons a g) ((finSuccAbove (1 : Fin (m + 3))) 0)))
              (harmTensor C d (m + 1) x (delAt 0 (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g)))))))
            (C.fSum (fun q' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.mul (kron C (fCons a (fCons a g) 1) (fCons a (fCons a g) ((finSuccAbove (1 : Fin (m + 3))) q'.succ)))
                (harmTensor C d (m + 1) x (delAt q'.succ (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g)))))))) = _
          have hq0 : C.fSum (fun a : Fin d =>
              C.mul (kron C (fCons a (fCons a g) 1) (fCons a (fCons a g) ((finSuccAbove (1 : Fin (m + 3))) 0)))
                    (harmTensor C d (m + 1) x (delAt 0 (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g)))))) =
              C.rNMul d (harmTensor C d (m + 1) x g) := by
            rw [C.fSum_congr _ (fun _ => harmTensor C d (m + 1) x g) (fun a => by
              have h1a : fCons a (fCons a g) 1 = a := rfl
              rw [h10, h1a, fCons_zero, delAt_zero_delAt_succ_fCons, delAt_zero_fCons]
              simp [kron, C.one_mul]), C.fSum_const]
          have hq1 : C.fSum (fun q' : Fin (m + 1) =>
              C.fSum (fun a : Fin d =>
                C.mul (kron C (fCons a (fCons a g) 1) (fCons a (fCons a g) ((finSuccAbove (1 : Fin (m + 3))) q'.succ)))
                      (harmTensor C d (m + 1) x (delAt q'.succ (delAt (0 : Fin (m + 2)).succ (fCons a (fCons a g))))))) =
              C.rNMul (m + 1) (harmTensor C d (m + 1) x g) := by
            rw [C.fSum_congr _ (fun _ => harmTensor C d (m + 1) x g) (fun q' => by
              rw [C.fSum_congr _ _ (fun a => by
                rw [h1s q', delAt_succ_delAt_succ_fCons, delAt_zero_fCons])]
              exact hdiag_g q'), C.fSum_const]
          rw [hq0, hq1, ← C.rNMul_add_left]
        -- p ≥ 2: q = 0 gives H_{m+1}(g), q = 1 gives H_{m+1}(g), q ≥ 2 gives 0 (by tracelessness of H_{m+1}.)
        have hp2 : C.fSum (fun p' : Fin (m + 1) =>
              C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
                C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q)))
                      (harmTensor C d (m + 1) x (delAt q (delAt p'.succ.succ (fCons a (fCons a g)))))))) =
            C.rNMul (2 * (m + 1)) (harmTensor C d (m + 1) x g) := by
          have hp_each : ∀ p' : Fin (m + 1),
              C.fSum (fun a : Fin d => C.fSum (fun q : Fin (m + 2) =>
                C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q)))
                      (harmTensor C d (m + 1) x (delAt q (delAt p'.succ.succ (fCons a (fCons a g))))))) =
              C.add (harmTensor C d (m + 1) x g) (harmTensor C d (m + 1) x g) := by
            intro p'
            rw [C.fSum_comm]
            have hs0 : (finSuccAbove p'.succ.succ) 0 = 0 := succAbove_succ_zero p'.succ
            have hs1 : (finSuccAbove p'.succ.succ) (0 : Fin (m + 1)).succ = 1 := by
              rw [succAbove_succ_succ p'.succ 0, succAbove_succ_zero p']; rfl
            show C.add
              (C.fSum (fun a : Fin d =>
                C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) 0)))
                      (harmTensor C d (m + 1) x (delAt 0 (delAt p'.succ.succ (fCons a (fCons a g)))))))
              (C.add
                (C.fSum (fun a : Fin d =>
                  C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) (0 : Fin (m + 1)).succ)))
                        (harmTensor C d (m + 1) x (delAt (0 : Fin (m + 1)).succ (delAt p'.succ.succ (fCons a (fCons a g)))))))
                (C.fSum (fun q' : Fin m =>
                  C.fSum (fun a : Fin d =>
                    C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q'.succ.succ)))
                          (harmTensor C d (m + 1) x (delAt q'.succ.succ (delAt p'.succ.succ (fCons a (fCons a g))))))))) = _
            have hq0 : C.fSum (fun a : Fin d =>
                C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) 0)))
                      (harmTensor C d (m + 1) x (delAt 0 (delAt p'.succ.succ (fCons a (fCons a g)))))) =
                harmTensor C d (m + 1) x g := by
              rw [C.fSum_congr _ _ (fun a => by
                rw [hs0, delAt_zero_delAt_succ_fCons, delAt_succ_fCons])]
              exact hdiag_g_sym p'
            have hq1 : C.fSum (fun a : Fin d =>
                C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) (0 : Fin (m + 1)).succ)))
                      (harmTensor C d (m + 1) x (delAt (0 : Fin (m + 1)).succ (delAt p'.succ.succ (fCons a (fCons a g)))))) =
                harmTensor C d (m + 1) x g := by
              rw [C.fSum_congr _ _ (fun a => by
                rw [hs1, delAt_succ_delAt_succ_fCons, delAt_zero_delAt_succ_fCons])]
              exact hdiag_g_sym p'
            have hq2 : C.fSum (fun q' : Fin m =>
                C.fSum (fun a : Fin d =>
                  C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q'.succ.succ)))
                        (harmTensor C d (m + 1) x (delAt q'.succ.succ (delAt p'.succ.succ (fCons a (fCons a g))))))) =
                C.zero := by
              cases m with
              | zero => rfl
              | succ m' =>
                have h0 : ∀ q' : Fin (m' + 1),
                    C.fSum (fun a : Fin d =>
                      C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q'.succ.succ)))
                            (harmTensor C d (m' + 2) x (delAt q'.succ.succ (delAt p'.succ.succ (fCons a (fCons a g)))))) =
                    C.zero := by
                  intro q'
                  have hs2 : (finSuccAbove p'.succ.succ) q'.succ.succ = ((finSuccAbove p') q').succ.succ := by
                    rw [succAbove_succ_succ p'.succ q'.succ, succAbove_succ_succ p' q']
                  have hrew : ∀ a : Fin d,
                      C.mul (kron C (fCons a (fCons a g) p'.succ.succ) (fCons a (fCons a g) ((finSuccAbove p'.succ.succ) q'.succ.succ)))
                            (harmTensor C d (m' + 2) x (delAt q'.succ.succ (delAt p'.succ.succ (fCons a (fCons a g))))) =
                      C.mul (kron C (g p') (g ((finSuccAbove p') q')))
                            (harmTensor C d (m' + 2) x (fCons a (fCons a (delAt q' (delAt p' g))))) := by
                    intro a
                    rw [hs2, delAt_succ_delAt_succ_fCons, delAt_succ_delAt_succ_fCons]; rfl
                  rw [C.fSum_congr _ _ hrew, C.fSum_mul_left, harmTensor_traceless C d hd x hx m' (delAt q' (delAt p' g)), C.mul_zero]
                rw [C.fSum_congr _ _ h0, C.fSum_zero]
            rw [hq0, hq1, hq2, C.add_zero]
          rw [C.fSum_congr _ _ hp_each, C.fSum_const]
          have h2h : C.add (harmTensor C d (m + 1) x g) (harmTensor C d (m + 1) x g) =
              C.rNMul 2 (harmTensor C d (m + 1) x g) := by
            show C.add _ _ = C.add (C.add C.zero _) _; rw [C.zero_add]
          rw [h2h, ← C.rNMul_mul_left, Nat.mul_comm (m + 1) 2]
        rw [hp0, hp1, hp2, ← C.rNMul_add_left, ← C.rNMul_add_left]
        congr 1; omega
      rw [hS1, hS2, ← C.rNMul_mul_left, ← C.rNMul_mul_left]
      have hcoeff : (d + 2 * (m + 1)) * (2 * radCoeff d (m + 2)) =
          radCoeff d (m + 2) * (2 * (d + 2 * (m + 1))) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (d + 2 * (m + 1)) (radCoeff d (m + 2)), Nat.mul_left_comm]
      rw [hcoeff, C.sub_self]
termination_by m => m

-- ============================================================================
-- Section 5: Frobenius Pairing Identities and Universal Gegenbauer PSD Theorem
-- ============================================================================

/-- Pairing `harmTensor C d k x` against `tensorPow C d k y` equals `gegenQ C d k ⟨x, y⟩`. -/
theorem frob_harmTensor_tensorPow {R : Type} (C : CRing R) (d : Nat)
    (x y : Fin d → R) (hy : C.dot d y y = C.one) :
    ∀ k : Nat, frob C d k (harmTensor C d k x) (tensorPow C d k y) = gegenQ C d k (C.dot d x y)
  | 0 => by simp [frob, harmTensor, tensorPow, gegenQ, C.one_mul]
  | 1 => by
      simp only [frob, harmTensor, tensorPow, gegenQ, CRing.dot]
      exact C.fSum_congr _ _ (fun a => by simp [fCons_zero, C.mul_one])
  | m + 2 => by
      have ih1 := frob_harmTensor_tensorPow C d x y hy (m + 1)
      have ih0 := frob_harmTensor_tensorPow C d x y hy m
      have hH : harmTensor C d (m + 2) x = fun f =>
          C.sub (C.rNMul (d + 2 * m)
                  (C.fSum (fun r : Fin (m + 2) => C.mul (x (f r)) (harmTensor C d (m + 1) x (delAt r f)))))
                (C.rNMul (radCoeff d (m + 1))
                  (C.fSum (fun p : Fin (m + 2) =>
                    C.fSum (fun q : Fin (m + 1) =>
                      C.mul (kron C (f p) (f ((finSuccAbove p) q)))
                            (harmTensor C d m x (delAt q (delAt p f))))))) := rfl
      rw [hH]
      unfold gegenQ
      rw [frob_sub_left, frob_rNMul_left, frob_rNMul_left, frob_fSum_left, frob_fSum_left]
      -- First term: each r : Fin (m + 2) contributes ⟨x, y⟩ * gegenQ (m + 1) ⟨x, y⟩
      have h1 : ∀ r : Fin (m + 2),
          frob C d (m + 2)
            (fun f => C.mul (x (f r)) (harmTensor C d (m + 1) x (delAt r f)))
            (tensorPow C d (m + 2) y) =
          C.mul (C.dot d x y) (gegenQ C d (m + 1) (C.dot d x y)) := by
        intro r
        rw [frob_insAt C d (m + 1) r]
        have hpt : ∀ a : Fin d,
            frob C d (m + 1)
              (fun g => C.mul (x (insAt r a g r)) (harmTensor C d (m + 1) x (delAt r (insAt r a g))))
              (fun g => tensorPow C d (m + 2) y (insAt r a g)) =
            C.mul (C.mul (x a) (y a)) (frob C d (m + 1) (harmTensor C d (m + 1) x) (tensorPow C d (m + 1) y)) := by
          intro a
          rw [frob_congr C d (m + 1) _ (fun g => C.mul (x a) (harmTensor C d (m + 1) x g))
                _ (fun g => C.mul (y a) (tensorPow C d (m + 1) y g))
                (fun g => by rw [insAt_self, delAt_insAt])
                (fun g => tensorPow_insAt C d (m + 1) r y a g)]
          rw [frob_mul_left_const, frob_comm, frob_mul_left_const, frob_comm, ← C.mul_assoc]
        rw [C.fSum_congr _ _ hpt, C.fSum_mul_right, ih1]; rfl
      -- Second term: each (p, q) contributes ⟨y, y⟩ * gegenQ m ⟨x, y⟩ = gegenQ m ⟨x, y⟩
      have h2 : ∀ p : Fin (m + 2),
          frob C d (m + 2)
            (fun f => C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (f p) (f ((finSuccAbove p) q))) (harmTensor C d m x (delAt q (delAt p f)))))
            (tensorPow C d (m + 2) y) =
          C.rNMul (m + 1) (gegenQ C d m (C.dot d x y)) := by
        intro p
        rw [frob_fSum_left]
        have hq : ∀ q : Fin (m + 1),
            frob C d (m + 2)
              (fun f => C.mul (kron C (f p) (f ((finSuccAbove p) q))) (harmTensor C d m x (delAt q (delAt p f))))
              (tensorPow C d (m + 2) y) =
            gegenQ C d m (C.dot d x y) := by
          intro q
          rw [frob_insAt C d (m + 1) p]
          have hp_pt : ∀ a : Fin d,
              frob C d (m + 1)
                (fun g => C.mul (kron C (insAt p a g p) (insAt p a g ((finSuccAbove p) q)))
                                (harmTensor C d m x (delAt q (delAt p (insAt p a g)))))
                (fun g => tensorPow C d (m + 2) y (insAt p a g)) =
              C.mul (C.mul (y a) (y a)) (gegenQ C d m (C.dot d x y)) := by
            intro a
            rw [frob_congr C d (m + 1) _ (fun g => C.mul (kron C a (g q)) (harmTensor C d m x (delAt q g)))
                  _ (fun g => C.mul (y a) (tensorPow C d (m + 1) y g))
                  (fun g => by
                    have hpg : insAt p a g ((finSuccAbove p) q) = g q := congrFun (delAt_insAt p a g) q
                    rw [insAt_self, hpg, delAt_insAt])
                  (fun g => tensorPow_insAt C d (m + 1) p y a g)]
            rw [frob_comm, frob_mul_left_const, frob_comm, frob_insAt C d m q]
            have hq_pt : ∀ b : Fin d,
                frob C d m
                  (fun h => C.mul (kron C a (insAt q b h q)) (harmTensor C d m x (delAt q (insAt q b h))))
                  (fun h => tensorPow C d (m + 1) y (insAt q b h)) =
                if a = b then C.mul (y a) (gegenQ C d m (C.dot d x y)) else C.zero := by
              intro b
              rw [frob_congr C d m _ (fun h => C.mul (kron C a b) (harmTensor C d m x h))
                    _ (fun h => C.mul (y b) (tensorPow C d m y h))
                    (fun h => by rw [insAt_self, delAt_insAt])
                    (fun h => tensorPow_insAt C d m q y b h)]
              rw [frob_mul_left_const, frob_comm, frob_mul_left_const, frob_comm, ih0]
              unfold kron
              by_cases hab : a = b
              · subst hab; simp [C.one_mul]
              · simp [hab, C.zero_mul]
            rw [C.fSum_congr _ _ hq_pt, C.fSum_single_sym, ← C.mul_assoc]
          rw [C.fSum_congr _ _ hp_pt, C.fSum_mul_right]
          change C.mul (C.dot d y y) (gegenQ C d m (C.dot d x y)) = _
          rw [hy, C.one_mul]
        rw [C.fSum_congr _ _ hq, C.fSum_const]
      rw [C.fSum_congr _ _ h1, C.fSum_const, ← C.rNMul_mul_left, Nat.mul_comm (d + 2 * m) (m + 2)]
      rw [C.fSum_congr _ _ h2, C.fSum_const, ← C.rNMul_mul_left, ← C.rNMul_mul_left]
      have hmul : radCoeff d (m + 1) * (m + 2) * (m + 1) = (m + 2) * (m + 1) * radCoeff d (m + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm (radCoeff d (m + 1))]
      rw [hmul]

/-- Any symmetric traceless tensor `T` is orthogonal to every `δ(f p, f ((finSuccAbove p) q)) * U(delAt q (delAt p f))`. -/
theorem frob_symm_traceless_delta_zero {R : Type} (C : CRing R) (d m : Nat)
    (T : (Fin (m + 2) → Fin d) → R)
    (hsym : IsSymm T)
    (htr : ∀ g : Fin m → Fin d, C.fSum (fun a : Fin d => T (fCons a (fCons a g))) = C.zero)
    (p : Fin (m + 2)) (q : Fin (m + 1)) (U : (Fin m → Fin d) → R) :
    frob C d (m + 2) T
      (fun f => C.mul (kron C (f p) (f ((finSuccAbove p) q))) (U (delAt q (delAt p f)))) = C.zero := by
  rw [frob_insAt C d (m + 1) p]
  have hp : ∀ a : Fin d,
      frob C d (m + 1) (fun g => T (insAt p a g))
        (fun g => C.mul (kron C (insAt p a g p) (insAt p a g ((finSuccAbove p) q)))
                        (U (delAt q (delAt p (insAt p a g))))) =
      frob C d m (fun h => T (insAt p a (insAt q a h))) U := by
    intro a
    rw [frob_congr C d (m + 1) _ (fun g => T (insAt p a g))
          _ (fun g => C.mul (kron C a (g q)) (U (delAt q g)))
          (fun _ => rfl)
          (fun g => by
            have hpg : insAt p a g ((finSuccAbove p) q) = g q := congrFun (delAt_insAt p a g) q
            rw [insAt_self, hpg, delAt_insAt])]
    rw [frob_insAt C d m q]
    have hq : ∀ b : Fin d,
        frob C d m (fun h => T (insAt p a (insAt q b h)))
          (fun h => C.mul (kron C a (insAt q b h q)) (U (delAt q (insAt q b h)))) =
        if a = b then frob C d m (fun h => T (insAt p a (insAt q a h))) U else C.zero := by
      intro b
      rw [frob_congr C d m _ (fun h => T (insAt p a (insAt q b h)))
            _ (fun h => C.mul (kron C a b) (U h))
            (fun _ => rfl)
            (fun h => by rw [insAt_self, delAt_insAt])]
      rw [frob_comm, frob_mul_left_const, frob_comm]
      unfold kron
      by_cases hab : a = b
      · subst hab; simp [C.one_mul]
      · simp [hab, C.zero_mul]
    rw [C.fSum_congr _ _ hq, C.fSum_single_sym]
  rw [C.fSum_congr _ _ hp, ← frob_fSum_left]
  -- Show ∑_a T(insAt p a (insAt q a h)) = 0 using symmetry + tracelessness.
  have hzero : ∀ h : Fin m → Fin d,
      C.fSum (fun a : Fin d => T (insAt p a (insAt q a h))) = C.zero := by
    intro h
    -- By insAt_eq_fCons_comp_inv, insAt p a (insAt q a h) = (fCons a (fCons a h)) ∘ σ for a permutation σ.
    let σ1 : FinPerm (m + 2) := moveToFront p
    let σ2 : FinPerm (m + 1) := moveToFront q
    -- Lift σ2 to Fin (m + 2) fixing 0:
    let σ2_lift : FinPerm (m + 2) := {
      toFun := fun i => Fin.cases 0 (fun j => (σ2.toFun j).succ) i
      invFun := fun i => Fin.cases 0 (fun j => (σ2.invFun j).succ) i
      left_inv := fun i => by
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; simp [σ2.left_inv]
      right_inv := fun i => by
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; simp [σ2.right_inv]
    }
    let σinv : FinPerm (m + 2) := {
      toFun := fun i => σ2_lift.invFun (σ1.invFun i)
      invFun := fun i => σ1.toFun (σ2_lift.toFun i)
      left_inv := fun i => by simp [σ1.right_inv, σ2_lift.right_inv]
      right_inv := fun i => by simp [σ1.left_inv, σ2_lift.left_inv]
    }
    have hpt : ∀ a : Fin d,
        T (insAt p a (insAt q a h)) = T (fCons a (fCons a h)) := by
      intro a
      have heq : insAt p a (insAt q a h) = fun i => fCons a (fCons a h) (σinv.toFun i) := by
        funext i
        rw [insAt_eq_fCons_comp_inv p a (insAt q a h)]
        change fCons a (insAt q a h) (σ1.invFun i) = fCons a (fCons a h) (σ2_lift.invFun (σ1.invFun i))
        refine Fin.cases ?_ ?_ (σ1.invFun i)
        · rfl
        · intro j
          simp only [fCons_succ, σ2_lift, Fin.cases_succ]
          rw [insAt_eq_fCons_comp_inv q a h]
      rw [heq]
      exact hsym σinv (fCons a (fCons a h))
    rw [C.fSum_congr _ _ hpt]
    exact htr h
  rw [frob_congr C d m _ (fun _ => C.zero) U U hzero (fun _ => rfl)]
  exact frob_zero_left C d m U

/-- Pairing any symmetric traceless `H_k(x)` with `H_k(y)` reduces to `alphaCoeff d k • frob(H_k(x), y^{⊗ k})`. -/
theorem frob_harmTensor_self_pair {R : Type} (C : CRing R) (d : Nat) (hd : 2 ≤ d)
    (x y : Fin d → R) (hx : C.dot d x x = C.one) (hy : C.dot d y y = C.one) :
    ∀ (k : Nat),
      frob C d k (harmTensor C d k x) (harmTensor C d k y) =
      C.rNMul (alphaCoeff d k) (gegenQ C d k (C.dot d x y)) := by
  -- Prove a slightly stronger general lemma: for ANY symmetric traceless T of rank k,
  -- frob(T, H_k(y)) = alphaCoeff d k • frob(T, y^{⊗ k}).
  have hgen : ∀ (k : Nat) (T : (Fin k → Fin d) → R),
      IsSymm T →
      (∀ (m : Nat) (hk : k = m + 2) (g : Fin m → Fin d),
        C.fSum (fun a : Fin d => T (fun i => fCons a (fCons a g) (cast (by rw [hk]) i))) = C.zero) →
      frob C d k T (harmTensor C d k y) = C.rNMul (alphaCoeff d k) (frob C d k T (tensorPow C d k y)) := by
    intro k
    induction k with
    | zero =>
      intro T _ _
      simp [frob, harmTensor, tensorPow, alphaCoeff, C.rNMul_one]
    | succ k' ih =>
      cases k' with
      | zero =>
        intro T _ _
        simp only [frob, harmTensor, tensorPow, alphaCoeff, C.rNMul_one]
        exact C.fSum_congr _ _ (fun a => by simp [fCons_zero, C.mul_one])
      | succ m =>
        intro T hsym htr
        have htr' : ∀ g : Fin m → Fin d, C.fSum (fun a : Fin d => T (fCons a (fCons a g))) = C.zero :=
          fun g => htr m rfl g
        have hHy : harmTensor C d (m + 2) y = fun f =>
            C.sub (C.rNMul (d + 2 * m)
                    (C.fSum (fun r : Fin (m + 2) => C.mul (y (f r)) (harmTensor C d (m + 1) y (delAt r f)))))
                  (C.rNMul (radCoeff d (m + 1))
                    (C.fSum (fun p : Fin (m + 2) =>
                      C.fSum (fun q : Fin (m + 1) =>
                        C.mul (kron C (f p) (f ((finSuccAbove p) q)))
                              (harmTensor C d m y (delAt q (delAt p f))))))) := rfl
        rw [hHy]
        rw [frob_sub_right, frob_rNMul_right, frob_rNMul_right, frob_fSum_right, frob_fSum_right]
        -- Second sum vanishes by tracelessness of T.
        have h2zero : C.fSum (fun p : Fin (m + 2) =>
            frob C d (m + 2) T (fun f => C.fSum (fun q : Fin (m + 1) =>
              C.mul (kron C (f p) (f ((finSuccAbove p) q))) (harmTensor C d m y (delAt q (delAt p f)))))) = C.zero := by
          have hp : ∀ p : Fin (m + 2),
              frob C d (m + 2) T (fun f => C.fSum (fun q : Fin (m + 1) =>
                C.mul (kron C (f p) (f ((finSuccAbove p) q))) (harmTensor C d m y (delAt q (delAt p f))))) = C.zero := by
            intro p
            rw [frob_fSum_right]
            rw [C.fSum_congr _ (fun _ => C.zero) (fun q =>
              frob_symm_traceless_delta_zero C d m T hsym htr' p q (harmTensor C d m y)), C.fSum_zero]
          rw [C.fSum_congr _ _ hp, C.fSum_zero]
        rw [h2zero, C.rNMul_of_zero, C.sub_zero]
        -- First sum: for each r : Fin (m + 2), define the contracted rank-(m+1) tensor
        -- T_r(g) = ∑_a y_a * T(insAt r a g). Show T_r is symmetric and traceless.
        have h1 : ∀ r : Fin (m + 2),
            frob C d (m + 2) T (fun f => C.mul (y (f r)) (harmTensor C d (m + 1) y (delAt r f))) =
            C.rNMul (alphaCoeff d (m + 1)) (frob C d (m + 2) T (tensorPow C d (m + 2) y)) := by
          intro r
          rw [frob_insAt C d (m + 1) r]
          let Tr : (Fin (m + 1) → Fin d) → R := fun g => C.fSum (fun a : Fin d => C.mul (y a) (T (insAt r a g)))
          have hlhs : C.fSum (fun a : Fin d =>
                frob C d (m + 1) (fun g => T (insAt r a g))
                  (fun g => C.mul (y (insAt r a g r)) (harmTensor C d (m + 1) y (delAt r (insAt r a g))))) =
              frob C d (m + 1) Tr (harmTensor C d (m + 1) y) := by
            rw [frob_fSum_left]
            exact C.fSum_congr _ _ (fun a => by
              rw [frob_congr C d (m + 1) _ (fun g => T (insAt r a g))
                    _ (fun g => C.mul (y a) (harmTensor C d (m + 1) y g))
                    (fun _ => rfl) (fun g => by rw [insAt_self, delAt_insAt])]
              rw [frob_comm, frob_mul_left_const, frob_comm, frob_mul_left_const])
          have hrhs : frob C d (m + 2) T (tensorPow C d (m + 2) y) =
              frob C d (m + 1) Tr (tensorPow C d (m + 1) y) := by
            rw [frob_insAt C d (m + 1) r, frob_fSum_left]
            exact C.fSum_congr _ _ (fun a => by
              rw [frob_congr C d (m + 1) _ (fun g => T (insAt r a g))
                    _ (fun g => C.mul (y a) (tensorPow C d (m + 1) y g))
                    (fun _ => rfl) (fun g => tensorPow_insAt C d (m + 1) r y a g)]
              rw [frob_comm, frob_mul_left_const, frob_comm, frob_mul_left_const])
          -- Prove Tr is symmetric
          have hTr_sym : IsSymm Tr := by
            intro τ g
            unfold Tr
            exact C.fSum_congr _ _ (fun a => by
              congr 1
              -- Lift τ to Fin (m + 2) fixing position 0, conjugate by moveToFront r
              let τ_lift : FinPerm (m + 2) := {
                toFun := fun i => Fin.cases 0 (fun j => (τ.toFun j).succ) i
                invFun := fun i => Fin.cases 0 (fun j => (τ.invFun j).succ) i
                left_inv := fun i => by refine Fin.cases rfl (fun j => by simp [τ.left_inv]) i
                right_inv := fun i => by refine Fin.cases rfl (fun j => by simp [τ.right_inv]) i
              }
              let σr := moveToFront r
              let ρ : FinPerm (m + 2) := {
                toFun := fun i => σr.toFun (τ_lift.toFun (σr.invFun i))
                invFun := fun i => σr.toFun (τ_lift.invFun (σr.invFun i))
                left_inv := fun i => by simp [σr.left_inv, τ_lift.left_inv, σr.right_inv]
                right_inv := fun i => by simp [σr.left_inv, τ_lift.right_inv, σr.right_inv]
              }
              have hcomp : insAt r a (fun j => g (τ.toFun j)) = fun i => insAt r a g (ρ.toFun i) := by
                funext i
                rw [insAt_eq_fCons_comp_inv r a (fun j => g (τ.toFun j)),
                    insAt_eq_fCons_comp_inv r a g]
                change fCons a (fun j => g (τ.toFun j)) (σr.invFun i) =
                       fCons a g (σr.invFun (σr.toFun (τ_lift.toFun (σr.invFun i))))
                rw [σr.left_inv]
                refine Fin.cases rfl (fun j => rfl) (σr.invFun i)
              rw [hcomp]
              exact hsym ρ (insAt r a g))
          -- Prove Tr is traceless (when m + 1 = m' + 2)
          have hTr_tr : ∀ (m' : Nat) (hk : m + 1 = m' + 2) (h : Fin m' → Fin d),
              C.fSum (fun b : Fin d => Tr (fun i => fCons b (fCons b h) (cast (by rw [hk]) i))) = C.zero := by
            intro m' hk h
            have hm : m = m' + 1 := by omega
            subst hm
            unfold Tr
            rw [C.fSum_comm]
            have h0 : ∀ a : Fin d,
                C.fSum (fun b : Fin d => C.mul (y a) (T (insAt r a (fCons b (fCons b h))))) = C.zero := by
              intro a
              rw [C.fSum_mul_left]
              -- Permute (a, b, b, h) to (b, b, a, h) via FinPerm.
              let cyc : FinPerm (m' + 3) := {
                toFun := fun i =>
                  if i.val = 0 then ⟨1, by omega⟩
                  else if i.val = 1 then ⟨2, by omega⟩
                  else if i.val = 2 then ⟨0, by omega⟩
                  else i
                invFun := fun i =>
                  if i.val = 0 then ⟨2, by omega⟩
                  else if i.val = 1 then ⟨0, by omega⟩
                  else if i.val = 2 then ⟨1, by omega⟩
                  else i
                left_inv := fun i => by
                  apply Fin.ext
                  by_cases h0 : i.val = 0
                  · simp [h0]
                  · by_cases h1 : i.val = 1
                    · simp [h1]
                    · by_cases h2 : i.val = 2
                      · simp [h2]
                      · simp [h0, h1, h2]
                right_inv := fun i => by
                  apply Fin.ext
                  by_cases h0 : i.val = 0
                  · simp [h0]
                  · by_cases h1 : i.val = 1
                    · simp [h1]
                    · by_cases h2 : i.val = 2
                      · simp [h2]
                      · simp [h0, h1, h2]
              }
              let σr := moveToFront r
              let ρ : FinPerm (m' + 3) := {
                toFun := fun i => cyc.invFun (σr.invFun i)
                invFun := fun i => σr.toFun (cyc.toFun i)
                left_inv := fun i => by simp [σr.right_inv, cyc.right_inv]
                right_inv := fun i => by simp [σr.left_inv, cyc.left_inv]
              }
              have hpt : ∀ b : Fin d,
                  T (insAt r a (fCons b (fCons b h))) = T (fCons b (fCons b (fCons a h))) := by
                intro b
                have heq : insAt r a (fCons b (fCons b h)) =
                    fun i => fCons b (fCons b (fCons a h)) (ρ.toFun i) := by
                  funext i
                  rw [insAt_eq_fCons_comp_inv r a (fCons b (fCons b h))]
                  change fCons a (fCons b (fCons b h)) (σr.invFun i) =
                         fCons b (fCons b (fCons a h)) (cyc.invFun (σr.invFun i))
                  generalize σr.invFun i = u
                  refine Fin.cases ?_ ?_ u
                  · have hc0 : cyc.invFun 0 = (0 : Fin (m' + 1)).succ.succ := by apply Fin.ext; rfl
                    rw [hc0]; rfl
                  · intro u1
                    refine Fin.cases ?_ ?_ u1
                    · have hc1 : cyc.invFun (0 : Fin (m' + 2)).succ = 0 := by apply Fin.ext; rfl
                      rw [hc1]; rfl
                    · intro u2
                      refine Fin.cases ?_ ?_ u2
                      · have hc2 : cyc.invFun (0 : Fin (m' + 1)).succ.succ = (0 : Fin (m' + 2)).succ := by apply Fin.ext; rfl
                        rw [hc2]; rfl
                      · intro u3
                        have hc3 : cyc.invFun u3.succ.succ.succ = u3.succ.succ.succ := by
                          apply Fin.ext
                          unfold cyc
                          have hne0 : u3.succ.succ.succ.val ≠ 0 := Nat.succ_ne_zero _
                          have hne1 : u3.succ.succ.succ.val ≠ 1 := fun h => Nat.succ_ne_zero _ (Nat.succ.inj h)
                          have hne2 : u3.succ.succ.succ.val ≠ 2 := fun h => Nat.succ_ne_zero _ (Nat.succ.inj (Nat.succ.inj h))
                          simp only [hne0, hne1, hne2, ↓reduceIte]
                        rw [hc3]; rfl
                rw [heq]
                exact hsym ρ (fCons b (fCons b (fCons a h)))
              rw [C.fSum_congr _ _ hpt, htr' (fCons a h), C.mul_zero]
            have hcast : ∀ (j : Fin d) (i : Fin d),
                C.mul (y j) (T (insAt r j (fun i_1 => fCons i (fCons i h) (cast (by rw [hk]) i_1)))) =
                C.mul (y j) (T (insAt r j (fCons i (fCons i h)))) := by
              intro j i; rfl
            rw [C.fSum_congr _ _ (fun j => C.fSum_congr _ _ (fun i => hcast j i)),
                C.fSum_congr _ _ h0, C.fSum_zero]
          rw [hlhs, hrhs]
          exact ih Tr hTr_sym hTr_tr
        rw [C.fSum_congr _ _ h1, C.fSum_const, ← C.rNMul_mul_left, ← C.rNMul_mul_left]
        show C.rNMul ((d + 2 * m) * (m + 2) * alphaCoeff d (m + 1)) (frob C d (m + 2) T (tensorPow C d (m + 2) y)) =
             C.rNMul ((m + 2) * (d + 2 * m) * alphaCoeff d (m + 1)) (frob C d (m + 2) T (tensorPow C d (m + 2) y))
        rw [Nat.mul_comm (d + 2 * m) (m + 2)]
  intro k
  have htr : ∀ (m : Nat) (hk : k = m + 2) (g : Fin m → Fin d),
      C.fSum (fun a : Fin d =>
        harmTensor C d k x (fun i => fCons a (fCons a g) (cast (by rw [hk]) i))) = C.zero := by
    intro m hk g
    subst hk
    exact harmTensor_traceless C d hd x hx m g
  rw [hgen k (harmTensor C d k x) (harmTensor_symm C d x k) htr,
      frob_harmTensor_tensorPow C d x y hy k]

/-- **Main Universal Theorem (Gegenbauer Positive Definiteness over Every `ORing R`):**
    For every dimension `d ≥ 2`, every degree `k : Nat`, every linearly ordered commutative ring
    `O : ORing R`, and every finite list `X` of unit vectors on `S^{d-1}(R)`,
    `0 ≤ ∑_{x ∈ X} ∑_{y ∈ X} gegenQ O.toCRing d k ⟨x, y⟩`. -/
theorem gegenbauer_psd_oring {R : Type} (O : ORing R) (d k : Nat) (hd : 2 ≤ d)
    (X : List (Fin d → R)) (hX : ∀ x ∈ X, O.toCRing.dot d x x = O.one) :
    O.le O.zero
      (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
        gegenQ O.toCRing d k (O.toCRing.dot d x y)) X) X) := by
  have hpos := alphaCoeff_pos d hd k
  apply O.rNMul_cancel_nonneg (alphaCoeff d k) hpos
  have hrew : O.toCRing.rNMul (alphaCoeff d k)
      (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
        gegenQ O.toCRing d k (O.toCRing.dot d x y)) X) X) =
      O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
        frob O.toCRing d k (harmTensor O.toCRing d k x) (harmTensor O.toCRing d k y)) X) X := by
    rw [← O.toCRing.rSumL_rNMul]
    exact O.toCRing.rSumL_congr _ _ X (fun x hx => by
      rw [← O.toCRing.rSumL_rNMul]
      exact O.toCRing.rSumL_congr _ _ X (fun y hy =>
        (frob_harmTensor_self_pair O.toCRing d hd x y (hX x hx) (hX y hy) k).symm))
  rw [hrew]
  exact frob_double_sum_nonneg O d k (harmTensor O.toCRing d k) X

-- ============================================================================
-- Section 6: Universal Delsarte Linear-Programming Upper Bound Engine
-- ============================================================================

/-- Weighted nonnegative Gegenbauer sum helper starting at degree `k`. -/
def gegenSumGo {R : Type} (C : CRing R) (d : Nat) : Nat → List Nat → R → R
  | _, [], _ => C.zero
  | k, c :: cs, t => C.add (C.rNMul c (gegenQ C d k t)) (gegenSumGo C d (k + 1) cs t)

/-- Weighted nonnegative Gegenbauer sum `∑_{k=0}^{coeffs.length - 1} c_k • gegenQ d k t`. -/
def gegenSum {R : Type} (C : CRing R) (d : Nat) (coeffs : List Nat) (t : R) : R :=
  gegenSumGo C d 0 coeffs t

/-- `UPoly` representation helper starting at degree `k`. -/
def gegenSumPolyGo (d : Nat) : Nat → List Nat → UPoly
  | _, [] => []
  | k, c :: cs => UPoly.add (UPoly.scale (c : Int) (gegenQPoly d k)) (gegenSumPolyGo d (k + 1) cs)

/-- `UPoly` representation of `gegenSum d coeffs`. -/
def gegenSumPoly (d : Nat) (coeffs : List Nat) : UPoly :=
  gegenSumPolyGo d 0 coeffs

theorem eval_gegenSumPolyGo {R : Type} (C : CRing R) (d : Nat) :
    ∀ (k : Nat) (cs : List Nat) (t : R),
      UPoly.eval C (gegenSumPolyGo d k cs) t = gegenSumGo C d k cs t
  | _, [], _ => rfl
  | k, c :: cs, t => by
      simp only [gegenSumPolyGo, gegenSumGo, UPoly.eval_add, UPoly.eval_scale,
                 C.rZMul_ofNat, eval_gegenQPoly]
      rw [eval_gegenSumPolyGo C d (k + 1) cs t]

theorem eval_gegenSumPoly {R : Type} (C : CRing R) (d : Nat) (coeffs : List Nat) (t : R) :
    UPoly.eval C (gegenSumPoly d coeffs) t = gegenSum C d coeffs t :=
  eval_gegenSumPolyGo C d 0 coeffs t

theorem gegenSumGo_psd {R : Type} (O : ORing R) (d : Nat) (hd : 2 ≤ d)
    (X : List (Fin d → R)) (hX : ∀ x ∈ X, O.toCRing.dot d x x = O.one) :
    ∀ (k : Nat) (cs : List Nat),
      O.le O.zero
        (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
          gegenSumGo O.toCRing d k cs (O.toCRing.dot d x y)) X) X)
  | _, [] => by
      have h0 : O.toCRing.rSumL (fun _ => O.toCRing.rSumL (fun _ => O.zero) X) X = O.zero := by
        rw [O.toCRing.rSumL_congr _ (fun _ => O.zero) X (fun _ _ => by
              rw [O.toCRing.rSumL_const, O.toCRing.rNMul_of_zero]),
            O.toCRing.rSumL_const, O.toCRing.rNMul_of_zero]
      simp only [gegenSumGo]
      rw [h0]; exact O.le_refl O.zero
  | k, c :: cs => by
      simp only [gegenSumGo]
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
      rw [hsplit]
      exact O.add_nonneg
        (O.rNMul_nonneg c (gegenbauer_psd_oring O d k hd X hX))
        (gegenSumGo_psd O d hd X hX (k + 1) cs)

/-- **Universal Delsarte Upper Bound Theorem over Every `ORing R`:**
    Given `d ≥ 2`, a polynomial `F : R → R`, positive integer `c0 > 0`, integer upper bound `M`,
    and nonnegative tail coefficients `tail : List Nat` such that:
    1. `F(t) = c0 + ∑_{k ≥ 1} tail[k-1] • gegenQ d k t` for all `t : R`,
    2. `F(1) = (c0 * M) • 1`,
    3. `F(t) ≤ 0` whenever `0 ≤ t + 1` and `2 t ≤ 1`,
    then every finite unit-sphere kissing configuration `X` in `R^d` satisfies `X.length ≤ M`. -/
theorem delsarte_upper_bound_oring {R : Type} (O : ORing R) (d : Nat) (hd : 2 ≤ d)
    (c0 M : Nat) (hc0 : 0 < c0) (tail : List Nat) (F : R → R)
    (hExp : ∀ t : R, F t = gegenSum O.toCRing d (c0 :: tail) t)
    (hDiag : F O.one = O.toCRing.rNMul (c0 * M) O.one)
    (hNonpos : ∀ t : R, O.le O.zero (O.add t O.one) → O.le (O.toCRing.rZMul 2 t) O.one → O.le (F t) O.zero)
    (X : List (Fin d → R)) (hK : IsUnitKissingRing d O X) :
    X.length ≤ M := by
  -- 1. Lower bound: c0 * |X|² • 1 ≤ ∑_{x,y} F(⟨x, y⟩)
  have hlower : O.le (O.toCRing.rNMul (c0 * (X.length * X.length)) O.one)
      (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => F (O.toCRing.dot d x y)) X) X) := by
    have hsplit : O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => F (O.toCRing.dot d x y)) X) X =
        O.add (O.toCRing.rNMul (c0 * (X.length * X.length)) O.one)
              (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
                gegenSumGo O.toCRing d 1 tail (O.toCRing.dot d x y)) X) X) := by
      rw [O.toCRing.rSumL_congr _ _ X (fun x _ => O.toCRing.rSumL_congr _ _ X (fun y _ => hExp _))]
      simp only [gegenSum, gegenSumGo, gegenQ]
      rw [O.toCRing.rSumL_congr _ _ X (fun x _ => O.toCRing.rSumL_add _ _ X), O.toCRing.rSumL_add]
      congr 1
      rw [O.toCRing.rSumL_congr _ (fun _ => O.toCRing.rNMul X.length (O.toCRing.rNMul c0 O.one)) X
            (fun _ _ => O.toCRing.rSumL_const _ X),
          O.toCRing.rSumL_const, ← O.toCRing.rNMul_mul_left, ← O.toCRing.rNMul_mul_left]
      congr 1; rw [Nat.mul_comm c0]
    rw [hsplit]
    have htail := gegenSumGo_psd O d hd X hK.1 1 tail
    have h1 := O.add_le_add_left _ _ (O.toCRing.rNMul (c0 * (X.length * X.length)) O.one) htail
    rw [O.toCRing.add_zero] at h1
    exact h1
  -- 2. Upper bound: ∑_{x,y} F(⟨x, y⟩) ≤ (c0 * M * |X|) • 1
  have hupper : O.le (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => F (O.toCRing.dot d x y)) X) X)
      (O.toCRing.rNMul (c0 * (M * X.length)) O.one) := by
    have hoff : X.Pairwise (fun a b => O.le (F (O.toCRing.dot d a b)) O.zero) := by
      have hmem : ∀ a b, a ∈ X → b ∈ X → O.le (O.toCRing.rZMul 2 (O.toCRing.dot d a b)) O.one →
          O.le (F (O.toCRing.dot d a b)) O.zero := fun a b ha hb h2 =>
        hNonpos (O.toCRing.dot d a b) (O.unit_dot_add_one_nonneg d a b (hK.1 a ha) (hK.1 b hb)) h2
      -- Lift Pairwise with membership
      clear hlower
      induction X with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        cases hK.2 with
        | cons ha has =>
          refine List.Pairwise.cons (fun b hb => hmem a b List.mem_cons_self (List.mem_cons_of_mem a hb) (ha b hb)) ?_
          exact ih ⟨fun x hx => hK.1 x (List.mem_cons_of_mem a hx), has⟩
            (fun x y hx hy => hmem x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
    -- Note: we only need diag on elements of X, so restrict f via `if x ∈ X`? Easier: prove double sum directly on X.
    have hdiag_le : ∀ L : List (Fin d → R),
        (∀ x ∈ L, O.toCRing.dot d x x = O.one) →
        L.Pairwise (fun a b => O.le (F (O.toCRing.dot d a b)) O.zero) →
        O.le (O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y => F (O.toCRing.dot d x y)) L) L)
             (O.toCRing.rNMul L.length (O.toCRing.rNMul (c0 * M) O.one)) := by
      intro L hU hP
      induction L with
      | nil => exact O.le_refl O.zero
      | cons x xs ih =>
        cases hP with
        | cons hx hxs =>
          simp only [CRing.rSumL, List.length_cons]
          have hrow : O.le (O.toCRing.rSumL (fun y => F (O.toCRing.dot d x y)) xs) O.zero := by
            have h0 := O.rSumL_le_rSumL (fun y => F (O.toCRing.dot d x y)) (fun _ => O.zero) xs hx
            rw [O.toCRing.rSumL_const, O.toCRing.rNMul_of_zero] at h0; exact h0
          have hcol : O.le (O.toCRing.rSumL (fun a => F (O.toCRing.dot d a x)) xs) O.zero := by
            have h0 := O.rSumL_le_rSumL (fun a => F (O.toCRing.dot d a x)) (fun _ => O.zero) xs (fun a ha => by
              rw [O.toCRing.dot_comm d a x]; exact hx a ha)
            rw [O.toCRing.rSumL_const, O.toCRing.rNMul_of_zero] at h0; exact h0
          rw [O.toCRing.rSumL_add, hU x List.mem_cons_self, hDiag]
          have hrest := ih (fun y hy => hU y (List.mem_cons_of_mem x hy)) hxs
          have h1 : O.le (O.add (O.toCRing.rNMul (c0 * M) O.one)
                                (O.toCRing.rSumL (fun y => F (O.toCRing.dot d x y)) xs))
                         (O.toCRing.rNMul (c0 * M) O.one) := by
            have := O.add_le_add_left _ _ (O.toCRing.rNMul (c0 * M) O.one) hrow
            rw [O.toCRing.add_zero] at this; exact this
          have h2 : O.le (O.add (O.toCRing.rSumL (fun a => F (O.toCRing.dot d a x)) xs)
                                (O.toCRing.rSumL (fun a => O.toCRing.rSumL (fun y => F (O.toCRing.dot d a y)) xs) xs))
                         (O.toCRing.rNMul xs.length (O.toCRing.rNMul (c0 * M) O.one)) := by
            have := O.add_le_add hcol hrest
            rw [O.zero_add] at this; exact this
          have h3 := O.add_le_add h1 h2
          exact O.le_trans _ _ _ h3 (by rw [O.add_comm]; exact O.le_refl _)
    have hdu := hdiag_le X hK.1 hoff
    rw [← O.toCRing.rNMul_mul_left] at hdu
    have hmul : X.length * (c0 * M) = c0 * (M * X.length) := by
      rw [Nat.mul_comm X.length (c0 * M), Nat.mul_assoc, Nat.mul_comm M X.length]
    rw [hmul] at hdu
    exact hdu
  -- 3. Combine: c0 * |X|² ≤ c0 * M * |X| ⇒ |X| ≤ M
  have hcomb : c0 * (X.length * X.length) ≤ c0 * (M * X.length) :=
    O.rNMul_one_le_iff _ _ (O.le_trans _ _ _ hlower hupper)
  have hsq : X.length * X.length ≤ M * X.length := Nat.le_of_mul_le_mul_left hcomb hc0
  cases hlen : X.length with
  | zero => exact Nat.zero_le M
  | succ n =>
    rw [hlen] at hsq
    exact Nat.le_of_mul_le_mul_right hsq (Nat.succ_pos n)


-- ============================================================================
-- Section 7: Frobenius Vanishing and Pointwise Harmonic Design Extraction
-- ============================================================================

/-- In any ORing R, a tensor with zero Frobenius self-inner-product vanishes identically. -/
theorem frob_self_eq_zero {R : Type} (O : ORing R) (d : Nat) :
    ∀ (k : Nat) (A : (Fin k → Fin d) → R),
      frob O.toCRing d k A A = O.zero → ∀ f : Fin k → Fin d, A f = O.zero
  | 0, A, h0, f => by
      have hsq : O.mul (A Fin.elim0) (A Fin.elim0) = O.zero := h0
      have heq : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [heq]
      exact O.eq_zero_of_sq_eq_zero hsq
  | k + 1, A, h0, f => by
      have hnn : ∀ a : Fin d, O.le O.zero (frob O.toCRing d k (fun g => A (fCons a g)) (fun g => A (fCons a g))) :=
        fun a => frob_self_nonneg O d k (fun g => A (fCons a g))
      have hall := O.fSum_eq_zero_of_nonneg _ hnn h0
      have ih := frob_self_eq_zero O d k (fun g => A (fCons (f 0) g)) (hall (f 0)) (delAt 0 f)
      have hf : fCons (f 0) (delAt 0 f) = f := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp [fCons, delAt, finSuccAbove_zero]
      rw [hf] at ih
      exact ih

/-- **Pointwise Spherical Design Extraction over Every ORing R:**
    If the double Gegenbauer sum ∑_{x ∈ X} ∑_{y ∈ X} Q_k^{(d)}(⟨x, y⟩) vanishes on a
    unit-sphere list X ⊂ S^{d-1}(R) (d ≥ 2), then:
    1. The harmonic tensor sum vanishes coordinatewise: ∀ f, ∑_{y ∈ X} H_k(y)(f) = 0.
    2. Pointwise at every unit vector x ∈ S^{d-1}(R), ∑_{y ∈ X} Q_k^{(d)}(⟨x, y⟩) = 0. -/
theorem harmTensor_sum_zero_of_gegenbauer_zero {R : Type} (O : ORing R) (d k : Nat) (hd : 2 ≤ d)
    (X : List (Fin d → R)) (hX : ∀ x ∈ X, O.toCRing.dot d x x = O.one)
    (hZero : O.toCRing.rSumL (fun x => O.toCRing.rSumL (fun y =>
      gegenQ O.toCRing d k (O.toCRing.dot d x y)) X) X = O.zero) :
    (∀ f : Fin k → Fin d, O.toCRing.rSumL (fun y => harmTensor O.toCRing d k y f) X = O.zero) ∧
    (∀ x : Fin d → R, O.toCRing.dot d x x = O.one →
      O.toCRing.rSumL (fun y => gegenQ O.toCRing d k (O.toCRing.dot d x y)) X = O.zero) := by
  let C := O.toCRing
  let S : (Fin k → Fin d) → R := fun f => C.rSumL (fun y => harmTensor C d k y f) X
  have hfrobS : frob C d k S S = O.zero := by
    have h1 : frob C d k S S =
        C.rSumL (fun x => C.rSumL (fun y => frob C d k (harmTensor C d k x) (harmTensor C d k y)) X) X := by
      rw [frob_rSumL_left]
      exact C.rSumL_congr _ _ X (fun x _ => frob_rSumL_right C d k (harmTensor C d k x) (harmTensor C d k) X)
    have h2 : C.rSumL (fun x => C.rSumL (fun y => frob C d k (harmTensor C d k x) (harmTensor C d k y)) X) X =
        C.rNMul (alphaCoeff d k) (C.rSumL (fun x => C.rSumL (fun y =>
          gegenQ C d k (C.dot d x y)) X) X) := by
      rw [← C.rSumL_rNMul]
      exact C.rSumL_congr _ _ X (fun x hx => by
        rw [← C.rSumL_rNMul]
        exact C.rSumL_congr _ _ X (fun y hy =>
          frob_harmTensor_self_pair C d hd x y (hX x hx) (hX y hy) k))
    rw [h1, h2, hZero, C.rNMul_of_zero]
  have hS0 : ∀ f : Fin k → Fin d, S f = O.zero := frob_self_eq_zero O d k S hfrobS
  refine ⟨hS0, ?_⟩
  intro x hx
  have hpair0 : frob C d k (harmTensor C d k x) S = O.zero := by
    rw [frob_congr C d k (harmTensor C d k x) (harmTensor C d k x) S (fun _ => O.zero) (fun _ => rfl) hS0,
        frob_zero_right]
  have hpair_eq : frob C d k (harmTensor C d k x) S =
      C.rNMul (alphaCoeff d k) (C.rSumL (fun y => gegenQ C d k (C.dot d x y)) X) := by
    rw [frob_rSumL_right, ← C.rSumL_rNMul]
    exact C.rSumL_congr _ _ X (fun y hy =>
      frob_harmTensor_self_pair C d hd x y hx (hX y hy) k)
  rw [hpair_eq] at hpair0
  exact O.rNMul_eq_zero_of_pos (alphaCoeff_pos d hd k) hpair0

end UnifiedKissing
