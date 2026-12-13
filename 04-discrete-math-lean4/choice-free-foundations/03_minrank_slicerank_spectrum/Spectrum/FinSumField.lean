-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Spectrum.DiscreteField

/-!
# Choice-Free Finite Sums, Support Enumeration, and Product Indexing Over Arbitrary Discrete Fields

Provides `finSum`, `dot`, `suppCount`, `findNonzero`, `skipCol`, `insertAt`, `suppIdx`,
canonical sum/product index bijections on `Fin`, and the Kronecker double-sum
factorization identity `finSum_prod` over any `[DiscreteField F]`.
-/

namespace Spectrum

open DiscreteField

variable {F : Type} [DiscreteField F]

theorem ite_of_true {α : Type} {p : Prop} [dp : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases dp with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem ite_of_false {α : Type} {p : Prop} [dp : Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases dp with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem dite_of_true {α : Type} {p : Prop} [dp : Decidable p]
    {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by
  cases dp with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem dite_of_false {α : Type} {p : Prop} [dp : Decidable p]
    {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by
  cases dp with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-- Constructive finite sum over `Fin n` in an arbitrary discrete field `F`. -/
def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => zero
  | n + 1, f => add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum (fun i : Fin n => f i.succ))

/-- Constructive inner product (dot product) of two vectors in `F^d`. -/
def dot {d : Nat} (u v : Fin d → F) : F :=
  finSum (fun t : Fin d => mul (u t) (v t))

/-- Constructive count of nonzero entries of a vector in `F^n`. -/
def suppCount : {n : Nat} → (Fin n → F) → Nat
  | 0, _ => 0
  | n + 1, f =>
      (if f ⟨0, Nat.zero_lt_succ n⟩ ≠ zero then 1 else 0) +
      suppCount (fun i : Fin n => f i.succ)

/-- Constructive search for a nonzero coordinate of a vector in `F^n`. -/
def findNonzero : {n : Nat} → (Fin n → F) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
      if f ⟨0, Nat.zero_lt_succ n⟩ ≠ zero then
        some ⟨0, Nat.zero_lt_succ n⟩
      else
        match findNonzero (fun i : Fin n => f i.succ) with
        | none => none
        | some i => some i.succ

theorem findNonzero_some :
    ∀ {n : Nat} {f : Fin n → F} {p : Fin n},
      findNonzero f = some p → f p ≠ zero
  | 0, _, _, h => by cases h
  | n + 1, f, p, h => by
    unfold findNonzero at h
    split at h
    · cases h; assumption
    · cases hf : findNonzero (fun i : Fin n => f i.succ) with
      | none => rw [hf] at h; cases h
      | some q =>
        rw [hf] at h
        cases h
        exact findNonzero_some (n := n) (f := fun i : Fin n => f i.succ) (p := q) hf

theorem findNonzero_none :
    ∀ {n : Nat} {f : Fin n → F},
      findNonzero f = none → ∀ i : Fin n, f i = zero
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
    unfold findNonzero at h
    split at h
    · cases h
    · rename_i h0
      cases hf : findNonzero (fun k : Fin n => f k.succ) with
      | some _ => rw [hf] at h; cases h
      | none =>
        cases i with
        | mk val hlt =>
          cases val with
          | zero =>
            cases (inferInstance : Decidable (f ⟨0, hlt⟩ = zero)) with
            | isTrue heq => exact heq
            | isFalse hne => exact False.elim (h0 hne)
          | succ k =>
            exact findNonzero_none (n := n) (f := fun j : Fin n => f j.succ) hf ⟨k, Nat.lt_of_succ_lt_succ hlt⟩

theorem finSum_ext :
    ∀ {n : Nat} {f g : Fin n → F}, (∀ i : Fin n, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, finSum_ext (fun i : Fin n => h i.succ)]

theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (zero : F)) = zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum, zero_add]
    exact finSum_zero (n := n)

theorem finSum_add :
    ∀ {n : Nat} (f g : Fin n → F),
      finSum (fun i => add (f i) (g i)) = add (finSum f) (finSum g)
  | 0, _, _ => (zero_add zero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ)]
    rw [add_assoc, ← add_assoc (g ⟨0, Nat.zero_lt_succ n⟩),
        add_comm (g ⟨0, Nat.zero_lt_succ n⟩), add_assoc, ← add_assoc]

theorem finSum_mul_left :
    ∀ {n : Nat} (c : F) (f : Fin n → F),
      finSum (fun i => mul c (f i)) = mul c (finSum f)
  | 0, c, _ => (mul_zero c).symm
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i : Fin n => f i.succ), ← left_distrib]

theorem finSum_mul_right :
    ∀ {n : Nat} (f : Fin n → F) (c : F),
      finSum (fun i => mul (f i) c) = mul (finSum f) c
  | 0, _, c => (zero_mul c).symm
  | n + 1, f, c => by
    simp only [finSum]
    rw [finSum_mul_right (fun i : Fin n => f i.succ) c, ← right_distrib]

theorem finSum_comm :
    ∀ {m n : Nat} (f : Fin m → Fin n → F),
      finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) =
      finSum (fun j : Fin n => finSum (fun i : Fin m => f i j))
  | 0, _, _ => by
    simp only [finSum]
    exact finSum_zero.symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm (fun i : Fin m => fun j : Fin n => f i.succ j)]
    rw [← finSum_add]

theorem finSum_delta :
    ∀ {n : Nat} (a : Fin n) (f : Fin n → F),
      finSum (fun i : Fin n => if i = a then f i else zero) = f a
  | 0, a, _ => Fin.elim0 a
  | n + 1, a, f => by
    cases a with
    | mk val hlt =>
      cases val with
      | zero =>
        simp only [finSum, ite_true]
        have hrest :
            finSum (fun i : Fin n => if i.succ = ⟨0, hlt⟩ then f i.succ else zero) = zero := by
          rw [finSum_ext (g := fun _ => zero)]
          · exact finSum_zero
          · intro i
            apply ite_of_false
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_succ] at hv
            omega
        rw [hrest, add_zero]
      | succ k =>
        simp only [finSum]
        have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hlt⟩ := by
          intro heq
          have hv : (0 : Nat) = k + 1 := congrArg Fin.val heq
          omega
        rw [ite_of_false h0, zero_add]
        have hrec :
            finSum (fun i : Fin n => if i.succ = ⟨k + 1, hlt⟩ then f i.succ else zero) =
            finSum (fun i : Fin n => if i = ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ then f i.succ else zero) := by
          apply finSum_ext
          intro i
          cases (inferInstance : Decidable (i = ⟨k, Nat.lt_of_succ_lt_succ hlt⟩)) with
          | isTrue heq =>
            have hs : i.succ = ⟨k + 1, hlt⟩ := by
              apply Fin.ext
              simp only [Fin.val_succ]
              have hv : i.val = k := congrArg Fin.val heq
              omega
            rw [ite_of_true hs, ite_of_true heq]
          | isFalse hne =>
            have hs : i.succ ≠ ⟨k + 1, hlt⟩ := by
              intro h1
              apply hne
              apply Fin.ext
              have hv : i.val + 1 = k + 1 := congrArg Fin.val h1
              show i.val = k
              omega
            rw [ite_of_false hs, ite_of_false hne]
        rw [hrec]
        exact finSum_delta ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ (fun i : Fin n => f i.succ)

theorem suppCount_const_one : ∀ {n : Nat}, suppCount (fun _ : Fin n => (one : F)) = n
  | 0 => rfl
  | n + 1 => by
    simp only [suppCount]
    rw [ite_of_true (one_ne_zero (F := F)), suppCount_const_one (n := n)]
    omega

theorem exists_nonzero_of_suppCount_pos :
    ∀ {n : Nat} {f : Fin n → F}, 0 < suppCount f → ∃ i : Fin n, f i ≠ zero
  | 0, _, h => by simp only [suppCount] at h; omega
  | n + 1, f, h => by
    cases (inferInstance : Decidable (f ⟨0, Nat.zero_lt_succ n⟩ ≠ zero)) with
    | isTrue h0 => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    | isFalse h0 =>
      simp only [suppCount, ite_of_false h0] at h
      have hpos : 0 < suppCount (fun i : Fin n => f i.succ) := by omega
      obtain ⟨j, hj⟩ := exists_nonzero_of_suppCount_pos hpos
      exact ⟨j.succ, hj⟩

/-- Skip index `p : Fin (m + 1)`, embedding `Fin m` into `Fin (m + 1)`. -/
def skipCol {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem skipCol_ne {m : Nat} (p : Fin (m + 1)) (j : Fin m) : skipCol p j ≠ p := by
  unfold skipCol
  split
  · rename_i hlt; intro heq; have hv : j.val = p.val := congrArg Fin.val heq; omega
  · rename_i hge; intro heq; have hv : j.val + 1 = p.val := congrArg Fin.val heq; omega

/-- Insert value `val` at coordinate `p`, placing `rest` on the remaining `m` coordinates. -/
def insertAt {α : Type} {m : Nat} (p : Fin (m + 1)) (val : α) (rest : Fin m → α) : Fin (m + 1) → α :=
  fun k =>
    if h1 : k.val < p.val then
      rest ⟨k.val, by omega⟩
    else if h2 : k.val = p.val then
      val
    else
      rest ⟨k.val - 1, by omega⟩

omit [DiscreteField F] in
theorem insertAt_self {m : Nat} (p : Fin (m + 1)) (val : F) (rest : Fin m → F) :
    insertAt p val rest p = val := by
  unfold insertAt
  have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl p.val
  rw [dite_of_false h1, dite_of_true rfl]

omit [DiscreteField F] in
theorem insertAt_skipCol {m : Nat} (p : Fin (m + 1)) (val : F) (rest : Fin m → F) (j : Fin m) :
    insertAt p val rest (skipCol p j) = rest j := by
  unfold skipCol insertAt
  cases (inferInstance : Decidable (j.val < p.val)) with
  | isTrue h =>
    rw [dite_of_true h, dite_of_true h]
  | isFalse h =>
    rw [dite_of_false h]
    have h1 : ¬ (j.val + 1 < p.val) := by omega
    have h2 : ¬ (j.val + 1 = p.val) := by omega
    rw [dite_of_false h1, dite_of_false h2]
    congr 1

theorem finSum_skipCol :
    ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → F),
      finSum f = add (f p) (finSum (fun j : Fin m => f (skipCol p j)))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := by apply Fin.ext; omega
    subst hp
    rfl
  | m + 1, p, f => by
    cases p with
    | mk pv hlt =>
      cases pv with
      | zero =>
        rw [finSum]
        congr 1
      | succ k =>
        let p' : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
        have ih := finSum_skipCol p' (fun i : Fin (m + 1) => f i.succ)
        have hLHS : finSum f = add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
            (add (f p'.succ) (finSum (fun j : Fin m => f (skipCol p' j).succ))) := by
          rw [finSum, ih]
        have hRHS_split :
            finSum (fun j : Fin (m + 1) => f (skipCol ⟨k + 1, hlt⟩ j)) =
            add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
                (finSum (fun j : Fin m => f (skipCol p' j).succ)) := by
          rw [finSum]
          have h0 : skipCol ⟨k + 1, hlt⟩ ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
            unfold skipCol
            rw [dite_of_true (Nat.zero_lt_succ k)]
          rw [h0]
          congr 1
          apply finSum_ext
          intro j
          have hsc : skipCol ⟨k + 1, hlt⟩ j.succ = (skipCol p' j).succ := by
            unfold skipCol
            cases (inferInstance : Decidable (j.val < k)) with
            | isTrue hjk =>
              have hs : j.succ.val < k + 1 := by simp only [Fin.val_succ]; omega
              rw [dite_of_true hs, dite_of_true hjk]
              apply Fin.ext; simp only [Fin.val_succ]
            | isFalse hjk =>
              have hs : ¬ (j.succ.val < k + 1) := by simp only [Fin.val_succ]; omega
              rw [dite_of_false hs, dite_of_false hjk]
              apply Fin.ext; simp only [Fin.val_succ]
          rw [hsc]
        rw [hLHS, hRHS_split]
        have hp_eq : p'.succ = ⟨k + 1, hlt⟩ := by apply Fin.ext; rfl
        rw [hp_eq]
        rw [← add_assoc, add_comm (f ⟨0, Nat.zero_lt_succ (m + 1)⟩), add_assoc]

theorem suppCount_skipCol :
    ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → F),
      suppCount f = (if f p ≠ zero then 1 else 0) + suppCount (fun j : Fin m => f (skipCol p j))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := by apply Fin.ext; omega
    subst hp
    rfl
  | m + 1, p, f => by
    cases p with
    | mk pv hlt =>
      cases pv with
      | zero =>
        rw [suppCount]
        congr 1
      | succ k =>
        let p' : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
        have ih := suppCount_skipCol p' (fun i : Fin (m + 1) => f i.succ)
        have hLHS : suppCount f =
            (if f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ≠ zero then 1 else 0) +
            ((if f p'.succ ≠ zero then 1 else 0) +
             suppCount (fun j : Fin m => f (skipCol p' j).succ)) := by
          rw [suppCount, ih]
        have hRHS_split :
            suppCount (fun j : Fin (m + 1) => f (skipCol ⟨k + 1, hlt⟩ j)) =
            (if f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ≠ zero then 1 else 0) +
            suppCount (fun j : Fin m => f (skipCol p' j).succ) := by
          rw [suppCount]
          have h0 : skipCol ⟨k + 1, hlt⟩ ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
            unfold skipCol
            rw [dite_of_true (Nat.zero_lt_succ k)]
          have h0ite : (if f (skipCol ⟨k + 1, hlt⟩ ⟨0, Nat.zero_lt_succ m⟩) ≠ zero then 1 else 0) =
              (if f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ≠ zero then 1 else 0) := by
            simp only [h0]
          rw [h0ite]
          congr 1
          have hfun : (fun j : Fin m => f (skipCol ⟨k + 1, hlt⟩ j.succ)) =
              (fun j : Fin m => f (skipCol p' j).succ) := by
            funext j
            congr 1
            unfold skipCol
            cases (inferInstance : Decidable (j.val < k)) with
            | isTrue hjk =>
              have hs : j.succ.val < k + 1 := by simp only [Fin.val_succ]; omega
              rw [dite_of_true hs, dite_of_true hjk]
              apply Fin.ext; simp only [Fin.val_succ]
            | isFalse hjk =>
              have hs : ¬ (j.succ.val < k + 1) := by simp only [Fin.val_succ]; omega
              rw [dite_of_false hs, dite_of_false hjk]
              apply Fin.ext; simp only [Fin.val_succ]
          rw [hfun]
        rw [hLHS, hRHS_split]
        have hp_eq : p'.succ = ⟨k + 1, hlt⟩ := by apply Fin.ext; rfl
        have hpite : (if f p'.succ ≠ zero then 1 else 0) = (if f ⟨k + 1, hlt⟩ ≠ zero then 1 else 0) := by
          simp only [hp_eq]
        rw [hpite]
        omega

/-- Constructive enumeration of the support of a vector `c : Fin n → F`. -/
def suppIdx : {n : Nat} → (c : Fin n → F) → Fin (suppCount c) → Fin n
  | 0, _, a => Fin.elim0 a
  | m + 1, c, a =>
    if h0 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ zero then
      if ha : a.val = 0 then
        ⟨0, Nat.zero_lt_succ m⟩
      else
        (suppIdx (fun i : Fin m => c i.succ)
          ⟨a.val - 1, by
            have hlt := a.isLt
            simp only [suppCount, ite_of_true h0] at hlt
            omega⟩).succ
    else
      (suppIdx (fun i : Fin m => c i.succ)
        ⟨a.val, by
          have hlt := a.isLt
          simp only [suppCount, ite_of_false h0] at hlt
          omega⟩).succ

theorem suppIdx_nonzero :
    ∀ {n : Nat} (c : Fin n → F) (a : Fin (suppCount c)),
      c (suppIdx c a) ≠ zero
  | 0, _, a => Fin.elim0 a
  | m + 1, c, a => by
    unfold suppIdx
    split
    · rename_i h0
      split
      · exact h0
      · exact suppIdx_nonzero (fun i : Fin m => c i.succ) _
    · exact suppIdx_nonzero (fun i : Fin m => c i.succ) _

theorem suppIdx_inj :
    ∀ {n : Nat} (c : Fin n → F) (a b : Fin (suppCount c)),
      suppIdx c a = suppIdx c b → a = b
  | 0, _, a, _, _ => Fin.elim0 a
  | m + 1, c, a, b, heq => by
    unfold suppIdx at heq
    cases (inferInstance : Decidable (c ⟨0, Nat.zero_lt_succ m⟩ ≠ zero)) with
    | isTrue h0 =>
      simp only [dite_of_true h0] at heq
      cases (inferInstance : Decidable (a.val = 0)) with
      | isTrue ha =>
        cases (inferInstance : Decidable (b.val = 0)) with
        | isTrue hb => apply Fin.ext; omega
        | isFalse hb =>
          simp only [dite_of_true ha, dite_of_false hb] at heq
          have hv : 0 = (suppIdx (fun i : Fin m => c i.succ) _).val + 1 := congrArg Fin.val heq
          omega
      | isFalse ha =>
        cases (inferInstance : Decidable (b.val = 0)) with
        | isTrue hb =>
          simp only [dite_of_false ha, dite_of_true hb] at heq
          have hv : (suppIdx (fun i : Fin m => c i.succ) _).val + 1 = 0 := congrArg Fin.val heq
          omega
        | isFalse hb =>
          simp only [dite_of_false ha, dite_of_false hb] at heq
          have hsub : suppIdx (fun i : Fin m => c i.succ)
              ⟨a.val - 1, by
                have hlt := a.isLt; simp only [suppCount, ite_of_true h0] at hlt; omega⟩ =
              suppIdx (fun i : Fin m => c i.succ)
              ⟨b.val - 1, by
                have hlt := b.isLt; simp only [suppCount, ite_of_true h0] at hlt; omega⟩ := by
            apply Fin.ext
            exact Nat.succ.inj (congrArg Fin.val heq)
          have hab := suppIdx_inj (fun i : Fin m => c i.succ) _ _ hsub
          apply Fin.ext
          have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          omega
    | isFalse h0 =>
      simp only [dite_of_false h0] at heq
      have hsub : suppIdx (fun i : Fin m => c i.succ)
          ⟨a.val, by
            have hlt := a.isLt; simp only [suppCount, ite_of_false h0] at hlt; omega⟩ =
          suppIdx (fun i : Fin m => c i.succ)
          ⟨b.val, by
            have hlt := b.isLt; simp only [suppCount, ite_of_false h0] at hlt; omega⟩ := by
        apply Fin.ext
        exact Nat.succ.inj (congrArg Fin.val heq)
      have hab := suppIdx_inj (fun i : Fin m => c i.succ) _ _ hsub
      apply Fin.ext
      exact congrArg (fun x : Fin (suppCount (fun i : Fin m => c i.succ)) => x.val) hab

/-! ### Disjoint-Sum and Product Indexing on `Fin` -/

/-- Cast helper for `finSum` across equal `Nat` bounds. -/
theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin a → F) :
    finSum f = finSum (fun k : Fin b => f ⟨k.val, h ▸ k.isLt⟩) := by
  subst h; rfl

theorem finSum_split_add :
    ∀ {m n : Nat} (f : Fin (m + n) → F),
      finSum f =
      add (finSum (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
          (finSum (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩))
  | 0, n, f => by
    rw [finSum_cast (Nat.zero_add n) f]
    simp only [finSum, zero_add]
    apply finSum_ext
    intro j
    congr 1
    apply Fin.ext
    show j.val = 0 + j.val
    omega
  | m + 1, n, f => by
    rw [finSum_cast (Nat.succ_add m n) f]
    rw [finSum, finSum]
    have hshift :
        finSum (fun i : Fin (m + n) => f ⟨i.succ.val, (Nat.succ_add m n) ▸ i.succ.isLt⟩) =
        finSum (fun k : Fin (m + n) => f ⟨k.val + 1, by omega⟩) := by
      apply finSum_ext; intro k; congr 1
    rw [hshift, finSum_split_add (m := m) (n := n) (fun k : Fin (m + n) => f ⟨k.val + 1, by omega⟩)]
    rw [add_assoc]
    congr 1
    congr 1
    apply finSum_ext; intro j; congr 1; apply Fin.ext; show m + j.val + 1 = m + 1 + j.val; omega

/-- Canonical pairing `Fin m × Fin n → Fin (m * n)` via `i * n + j`. -/
def finPair {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩

/-- Choice-free proof of `a / n < m` from `a < m * n` (avoids `Classical.choice`). -/
theorem div_lt_of_lt_mul_cf {a m n : Nat} (h : a < m * n) : a / n < m := by
  cases (inferInstance : Decidable (a / n < m)) with
  | isTrue hlt => exact hlt
  | isFalse hge =>
    exfalso
    have hmle : m ≤ a / n := Nat.le_of_not_lt hge
    have hmul : m * n ≤ (a / n) * n := Nat.mul_le_mul_right n hmle
    have hdiv : (a / n) * n + a % n = a := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod a n
    have h1 : (a / n) * n ≤ a :=
      Eq.mp (congrArg (fun x => (a / n) * n ≤ x) hdiv) (Nat.le_add_right ((a / n) * n) (a % n))
    have hle : m * n ≤ a := Nat.le_trans hmul h1
    exact Nat.not_lt_of_le hle h

/-- First projection `Fin (m * n) → Fin m`. -/
def finFst {m n : Nat} (p : Fin (m * n)) : Fin m :=
  ⟨p.val / n, div_lt_of_lt_mul_cf p.isLt⟩

/-- Second projection `Fin (m * n) → Fin n`. -/
def finSnd {m n : Nat} (p : Fin (m * n)) : Fin n :=
  ⟨p.val % n, by
    have hn : 0 < n := by
      cases n with
      | zero => have h := p.isLt; simp only [Nat.mul_zero] at h; omega
      | succ k => exact Nat.zero_lt_succ k
    exact Nat.mod_lt p.val hn⟩

theorem finFst_finPair {m n : Nat} (i : Fin m) (j : Fin n) :
    finFst (finPair i j) = i := by
  apply Fin.ext
  show (i.val * n + j.val) / n = i.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem finSnd_finPair {m n : Nat} (i : Fin m) (j : Fin n) :
    finSnd (finPair i j) = j := by
  apply Fin.ext
  show (i.val * n + j.val) % n = j.val
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem finPair_finFst_finSnd {m n : Nat} (p : Fin (m * n)) :
    finPair (finFst p) (finSnd p) = p := by
  apply Fin.ext
  show (p.val / n) * n + (p.val % n) = p.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p.val n

theorem finPair_inj {m n : Nat} {i1 i2 : Fin m} {j1 j2 : Fin n}
    (h : finPair i1 j1 = finPair i2 j2) : i1 = i2 ∧ j1 = j2 := by
  constructor
  · rw [← finFst_finPair i1 j1, ← finFst_finPair i2 j2, h]
  · rw [← finSnd_finPair i1 j1, ← finSnd_finPair i2 j2, h]

/-- Double-sum flattening over `Fin (m * n)`. -/
theorem finSum_prod_curry :
    ∀ {m n : Nat} (f : Fin (m * n) → F),
      finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n => f (finPair i j)))
  | 0, n, f => by
    rw [finSum_cast (Nat.zero_mul n) f]
    rfl
  | m + 1, n, f => by
    have h_eq : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [finSum_cast h_eq f]
    rw [finSum_split_add (m := n) (n := m * n)]
    simp only [finSum]
    congr 1
    · apply finSum_ext
      intro j
      congr 1
      apply Fin.ext
      show j.val = 0 * n + j.val
      omega
    · rw [finSum_prod_curry (m := m) (n := n)]
      apply finSum_ext
      intro i
      apply finSum_ext
      intro j
      congr 1
      apply Fin.ext
      show n + (i.val * n + j.val) = (i.val + 1) * n + j.val
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Kronecker Product Sum Factorization:**
    `∑_{p : Fin (m * n)} f (fst p) * g (snd p) = (∑_i f i) * (∑_j g j)`. -/
theorem finSum_prod {m n : Nat} (f : Fin m → F) (g : Fin n → F) :
    finSum (fun p : Fin (m * n) => mul (f (finFst p)) (g (finSnd p))) =
    mul (finSum f) (finSum g) := by
  rw [finSum_prod_curry]
  have h1 :
      finSum (fun i : Fin m => finSum (fun j : Fin n =>
        mul (f (finFst (finPair i j))) (g (finSnd (finPair i j))))) =
      finSum (fun i : Fin m => mul (f i) (finSum g)) := by
    apply finSum_ext
    intro i
    rw [← finSum_mul_left]
    apply finSum_ext
    intro j
    rw [finFst_finPair, finSnd_finPair]
  rw [h1, finSum_mul_right]

end Spectrum
