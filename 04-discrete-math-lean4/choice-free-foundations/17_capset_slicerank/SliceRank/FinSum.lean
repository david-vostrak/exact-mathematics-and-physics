-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import SliceRank.ZMod3

namespace SliceRank

/-- Constructive finite sum over `Fin n` in `F3`. -/
def finSum : {n : Nat} → (Fin n → F3) → F3
  | 0, _ => F3.z0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun i : Fin n => f i.succ)

/-- Constructive finite product over `Fin n` in `F3`. -/
def finProd : {n : Nat} → (Fin n → F3) → F3
  | 0, _ => F3.z1
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ * finProd (fun i : Fin n => f i.succ)

/-- Constructive count of nonzero entries of a vector in `F3^n`. -/
def suppCount : {n : Nat} → (Fin n → F3) → Nat
  | 0, _ => 0
  | n + 1, f =>
      (if f ⟨0, Nat.zero_lt_succ n⟩ ≠ F3.z0 then 1 else 0) +
      suppCount (fun i : Fin n => f i.succ)

/-- Constructive search for a nonzero coordinate of a vector in `F3^n`. -/
def findNonzero : {n : Nat} → (Fin n → F3) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
      if f ⟨0, Nat.zero_lt_succ n⟩ ≠ F3.z0 then
        some ⟨0, Nat.zero_lt_succ n⟩
      else
        match findNonzero (fun i : Fin n => f i.succ) with
        | none => none
        | some i => some i.succ

theorem findNonzero_some :
    ∀ {n : Nat} {f : Fin n → F3} {p : Fin n},
      findNonzero f = some p → f p ≠ F3.z0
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
    ∀ {n : Nat} {f : Fin n → F3},
      findNonzero f = none → ∀ i : Fin n, f i = F3.z0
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
            cases hv : f ⟨0, hlt⟩ with
            | z0 => rfl
            | z1 => exact False.elim (h0 (by rw [hv]; intro hc; cases hc))
            | z2 => exact False.elim (h0 (by rw [hv]; intro hc; cases hc))
          | succ k =>
            exact findNonzero_none (n := n) (f := fun j : Fin n => f j.succ) hf ⟨k, Nat.lt_of_succ_lt_succ hlt⟩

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

theorem dite_of_true {α : Type} {p : Prop} [dp : Decidable p] {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by
  cases dp with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem dite_of_false {α : Type} {p : Prop} [dp : Decidable p] {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by
  cases dp with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem exists_nonzero_of_suppCount_pos :
    ∀ {n : Nat} {f : Fin n → F3},
      0 < suppCount f → ∃ i : Fin n, f i ≠ F3.z0
  | 0, _, h => by simp [suppCount] at h
  | n + 1, f, h => by
    unfold suppCount at h
    by_cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ ≠ F3.z0
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    · have hsub : 0 < suppCount (fun i : Fin n => f i.succ) := by
        rw [ite_of_false h0] at h
        omega
      obtain ⟨i, hi⟩ := exists_nonzero_of_suppCount_pos (n := n) (f := fun i : Fin n => f i.succ) hsub
      exact ⟨i.succ, hi⟩

theorem finSum_ext :
    ∀ {n : Nat} {f g : Fin n → F3},
      (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, finSum_ext (fun i => h i.succ)]

theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => F3.z0) = F3.z0
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero (n := n)]
    rfl

theorem finSum_add :
    ∀ {n : Nat} (f g : Fin n → F3),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ)]
    rw [F3.add_assoc, ← F3.add_assoc (g _), F3.add_comm (g _), F3.add_assoc (finSum _), ← F3.add_assoc]

theorem finSum_mul_left :
    ∀ {n : Nat} (c : F3) (f : Fin n → F3),
      finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => (F3.mul_zero c).symm
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i : Fin n => f i.succ), ← F3.left_distrib]

theorem finSum_mul_right :
    ∀ {n : Nat} (f : Fin n → F3) (c : F3),
      finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => (F3.zero_mul c).symm
  | n + 1, f, c => by
    simp only [finSum]
    rw [finSum_mul_right (fun i : Fin n => f i.succ) c, ← F3.right_distrib]

theorem finSum_comm :
    ∀ {m n : Nat} (f : Fin m → Fin n → F3),
      finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    simp only [finSum]
    exact (finSum_zero).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm (fun (i : Fin m) (j : Fin n) => f i.succ j)]
    rw [← finSum_add (fun j : Fin n => f ⟨0, Nat.zero_lt_succ m⟩ j)]

theorem finSum_delta :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → F3),
      finSum (fun i => if i = j then f i else F3.z0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, ⟨0, hlt⟩, f => by
    change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, hlt⟩ then f ⟨0, Nat.zero_lt_succ n⟩ else F3.z0) +
      finSum (fun i : Fin n => if i.succ = ⟨0, hlt⟩ then f i.succ else F3.z0) = f ⟨0, hlt⟩
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, hlt⟩ := rfl
    rw [ite_of_true h0]
    have hrest : finSum (fun i : Fin n => if i.succ = ⟨0, hlt⟩ then f i.succ else F3.z0) = F3.z0 := by
      rw [finSum_ext (g := fun _ => F3.z0)]
      · exact finSum_zero
      · intro i
        have hne : i.succ ≠ ⟨0, hlt⟩ := by
          intro heq
          have : i.val + 1 = 0 := congrArg Fin.val heq
          omega
        rw [ite_of_false hne]
    rw [hrest, F3.add_zero]
  | n + 1, ⟨k + 1, hlt⟩, f => by
    change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨k + 1, hlt⟩ then f ⟨0, Nat.zero_lt_succ n⟩ else F3.z0) +
      finSum (fun i : Fin n => if i.succ = ⟨k + 1, hlt⟩ then f i.succ else F3.z0) = f ⟨k + 1, hlt⟩
    have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hlt⟩ := by
      intro heq
      have : 0 = k + 1 := congrArg Fin.val heq
      omega
    rw [ite_of_false hne, F3.zero_add]
    have hstep :
        finSum (fun i : Fin n => if i.succ = ⟨k + 1, hlt⟩ then f i.succ else F3.z0) =
        finSum (fun i : Fin n => if i = ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ then f i.succ else F3.z0) := by
      apply finSum_ext
      intro i
      have hiff : i.succ = ⟨k + 1, hlt⟩ ↔ i = ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ := by
        constructor
        · intro heq
          apply Fin.ext
          have hv : i.val + 1 = k + 1 := congrArg Fin.val heq
          exact Nat.succ.inj hv
        · intro heq
          apply Fin.ext
          have hv : i.val = k := congrArg Fin.val heq
          exact congrArg Nat.succ hv
      by_cases hi : i = ⟨k, Nat.lt_of_succ_lt_succ hlt⟩
      · rw [ite_of_true (hiff.mpr hi), ite_of_true hi]
      · rw [ite_of_false (fun h => hi (hiff.mp h)), ite_of_false hi]
    rw [hstep]
    exact finSum_delta ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ (fun i => f i.succ)

theorem finProd_one :
    ∀ {n : Nat} {f : Fin n → F3},
      (∀ i, f i = F3.z1) → finProd f = F3.z1
  | 0, _, _ => rfl
  | n + 1, f, h => by
    simp only [finProd]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, finProd_one (fun i => h i.succ)]
    rfl

theorem finProd_eq_zero_of_exists :
    ∀ {n : Nat} {f : Fin n → F3},
      (∃ i : Fin n, f i = F3.z0) → finProd f = F3.z0
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, ⟨⟨0, _⟩, hi⟩ => by
    simp only [finProd]
    rw [hi]
    exact F3.zero_mul _
  | n + 1, f, ⟨⟨k + 1, hlt⟩, hi⟩ => by
    simp only [finProd]
    have hrest : finProd (fun i : Fin n => f i.succ) = F3.z0 :=
      finProd_eq_zero_of_exists ⟨⟨k, Nat.lt_of_succ_lt_succ hlt⟩, hi⟩
    rw [hrest]
    exact F3.mul_zero _

/-- Column-skipping injection `skipCol p : Fin m → Fin (m + 1)` omitting index `p`. -/
def skipCol : {m : Nat} → Fin (m + 1) → Fin m → Fin (m + 1)
  | 0, _, j => Fin.elim0 j
  | _ + 1, ⟨0, _⟩, j => j.succ
  | m + 1, ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ (m + 1)⟩
  | m + 1, ⟨k + 1, hlt⟩, ⟨j + 1, hj⟩ =>
      (skipCol (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ

/-- Insert a value `val` at coordinate `p` into a length-`m` vector `c'`. -/
def insertAt : {m : Nat} → Fin (m + 1) → F3 → (Fin m → F3) → (Fin (m + 1) → F3)
  | 0, _, val, _, _ => val
  | _ + 1, ⟨0, _⟩, val, _, ⟨0, _⟩ => val
  | _ + 1, ⟨0, _⟩, _, c', ⟨i + 1, hi⟩ => c' ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  | m + 1, ⟨_ + 1, _⟩, _, c', ⟨0, _⟩ => c' ⟨0, Nat.zero_lt_succ m⟩
  | m + 1, ⟨k + 1, hlt⟩, val, c', ⟨i + 1, hi⟩ =>
      insertAt (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ val
        (fun j : Fin m => c' j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem insertAt_self :
    ∀ {m : Nat} (p : Fin (m + 1)) (val : F3) (c' : Fin m → F3),
      insertAt p val c' p = val
  | 0, _, _, _ => rfl
  | _ + 1, ⟨0, _⟩, _, _ => rfl
  | m + 1, ⟨k + 1, hlt⟩, val, c' =>
      insertAt_self (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ val (fun j : Fin m => c' j.succ)

theorem insertAt_skipCol :
    ∀ {m : Nat} (p : Fin (m + 1)) (val : F3) (c' : Fin m → F3) (j : Fin m),
      insertAt p val c' (skipCol p j) = c' j
  | 0, _, _, _, j => Fin.elim0 j
  | _ + 1, ⟨0, _⟩, _, _, _ => rfl
  | _ + 1, ⟨_ + 1, _⟩, _, _, ⟨0, _⟩ => rfl
  | m + 1, ⟨k + 1, hlt⟩, val, c', ⟨j + 1, hj⟩ =>
      insertAt_skipCol (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ val
        (fun i : Fin m => c' i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem finSum_skipCol :
    ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → F3),
      finSum f = f p + finSum (fun j : Fin m => f (skipCol p j))
  | 0, ⟨0, _⟩, f => by simp [finSum]
  | 0, ⟨_ + 1, hlt⟩, _ => by omega
  | _ + 1, ⟨0, _⟩, _ => rfl
  | m + 1, ⟨k + 1, hlt⟩, f => by
    have h1 : finSum f = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + finSum (fun i : Fin (m + 1) => f i.succ) := rfl
    have h2 :
        finSum (fun j : Fin (m + 1) => f (skipCol ⟨k + 1, hlt⟩ j)) =
        f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
        finSum (fun j : Fin m => f (skipCol (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ j).succ) := rfl
    rw [h1, h2]
    have ih := finSum_skipCol (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ (fun i : Fin (m + 1) => f i.succ)
    rw [ih]
    have hp : (⟨k, Nat.lt_of_succ_lt_succ hlt⟩ : Fin (m + 1)).succ = ⟨k + 1, hlt⟩ := rfl
    rw [hp, ← F3.add_assoc, F3.add_comm (f ⟨0, _⟩), F3.add_assoc]

theorem suppCount_skipCol :
    ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → F3),
      suppCount f =
        (if f p ≠ F3.z0 then 1 else 0) +
        suppCount (fun j : Fin m => f (skipCol p j))
  | 0, ⟨0, _⟩, f => by simp [suppCount]
  | 0, ⟨_ + 1, hlt⟩, _ => by omega
  | _ + 1, ⟨0, _⟩, _ => rfl
  | m + 1, ⟨k + 1, hlt⟩, f => by
    have h1 :
        suppCount f =
        (if f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ≠ F3.z0 then 1 else 0) +
        suppCount (fun i : Fin (m + 1) => f i.succ) := rfl
    have h2 :
        suppCount (fun j : Fin (m + 1) => f (skipCol ⟨k + 1, hlt⟩ j)) =
        (if f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ≠ F3.z0 then 1 else 0) +
        suppCount (fun j : Fin m => f (skipCol (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ j).succ) := rfl
    rw [h1, h2]
    have ih := suppCount_skipCol (m := m) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ (fun i : Fin (m + 1) => f i.succ)
    have hp : (⟨k, Nat.lt_of_succ_lt_succ hlt⟩ : Fin (m + 1)).succ = ⟨k + 1, hlt⟩ := rfl
    rw [ih, hp]
    omega

theorem suppCount_const_one : ∀ {n : Nat}, suppCount (fun _ : Fin n => F3.z1) = n
  | 0 => rfl
  | n + 1 => by
    change (if F3.z1 ≠ F3.z0 then 1 else 0) + suppCount (fun _ : Fin n => F3.z1) = n + 1
    have hne : F3.z1 ≠ F3.z0 := by intro h; cases h
    rw [ite_of_true hne, suppCount_const_one]
    omega

end SliceRank
