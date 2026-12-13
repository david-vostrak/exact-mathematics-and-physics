/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Choice-Free Finite Subsets of `Fin n`

Computable representation of finite subsets of `Fin n` as characteristic functions
`Fin n → Bool`, with decidable equality, full Boolean set algebra, exact cardinality
identities, exhaustive enumeration `allSubsets`, and integer weight sums.
Zero Mathlib, zero `Classical.choice`.
-/

namespace UniversalMatroid

/-! ## 1. Canonical Enumeration of `Fin n` -/

/-- Canonical list `[0, 1, ..., n - 1]` of all elements of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact List.Mem.head _
    | succ j => exact List.Mem.tail _ (List.mem_map_of_mem (ih j))

private theorem nodup_map_of_inj {α : Type u} {β : Type v} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj h.2⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact h.1 (hinj b a hfb ▸ hb)

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj (fun a b h => Fin.succ_inj.mp h) ih⟩
    intro hmem
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
    have h0 : j.val + 1 = 0 := congrArg Fin.val hj
    exact Nat.succ_ne_zero j.val h0

/-- Constructive existential extraction from a negated universal quantifier over a list. -/
theorem exists_of_not_forall_mem {α : Type u} {p : α → Prop} [DecidablePred p] :
    ∀ {l : List α}, ¬ (∀ x ∈ l, p x) → ∃ x ∈ l, ¬ p x
  | [], h => absurd (fun _ hx => nomatch hx) h
  | a :: xs, h =>
    if ha : p a then
      let ⟨x, hx, hpx⟩ := exists_of_not_forall_mem (l := xs) (fun hall =>
        h (fun y hy => by
          cases hy with
          | head => exact ha
          | tail _ hy' => exact hall y hy'))
      ⟨x, List.Mem.tail _ hx, hpx⟩
    else
      ⟨a, List.Mem.head _, ha⟩

/-- Constructive decidability of `∀ i : Fin n, p i`. -/
instance decidableForallFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i : Fin n, p i) :=
  if h : ∀ i ∈ finList n, p i then
    isTrue (fun i => h i (mem_finList i))
  else
    isFalse (fun hall => h (fun i _ => hall i))

/-- Constructive decidability of `∃ i : Fin n, p i`. -/
instance decidableExistsFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i : Fin n, p i) :=
  if h : ∃ i ∈ finList n, p i then
    isTrue (let ⟨i, _, hi⟩ := h; ⟨i, hi⟩)
  else
    isFalse (fun ⟨i, hi⟩ => h ⟨i, mem_finList i, hi⟩)

/-- Constructive extraction of a witness `i : Fin n` with `¬ p i`. -/
theorem exists_of_not_forall_fin {n : Nat} {p : Fin n → Prop} [DecidablePred p]
    (h : ¬ ∀ i : Fin n, p i) : ∃ i : Fin n, ¬ p i := by
  have h1 : ¬ ∀ i ∈ finList n, p i := fun hall => h (fun i => hall i (mem_finList i))
  obtain ⟨i, _, hi⟩ := exists_of_not_forall_mem h1
  exact ⟨i, hi⟩

/-- Order-preserving injection `Fin n → Fin (n + 1)` omitting `p`. -/
def finSuccAbove {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < p.val then
    ⟨j.val, Nat.lt_trans h p.isLt⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem finSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) : finSuccAbove p j ≠ p := by
  unfold finSuccAbove
  split
  · next hlt => intro h; exact Nat.ne_of_lt hlt (congrArg Fin.val h)
  · next hge =>
    intro h
    have hval : j.val + 1 = p.val := congrArg Fin.val h
    exact hge (by rw [← hval]; exact Nat.lt_succ_self j.val)

theorem finSuccAbove_inj {n : Nat} (p : Fin (n + 1)) {j₁ j₂ : Fin n}
    (h : finSuccAbove p j₁ = finSuccAbove p j₂) : j₁ = j₂ := by
  have hval : (finSuccAbove p j₁).val = (finSuccAbove p j₂).val := congrArg Fin.val h
  by_cases h1 : j₁.val < p.val <;> by_cases h2 : j₂.val < p.val
  · simp [finSuccAbove, h1, h2] at hval; exact Fin.ext hval
  · simp [finSuccAbove, h1, h2] at hval; omega
  · simp [finSuccAbove, h1, h2] at hval; omega
  · simp [finSuccAbove, h1, h2] at hval; exact Fin.ext hval

/-! ## 2. Finite Subsets of `Fin n` -/

/-- A subset of `Fin n`, represented computably by its characteristic function. -/
structure FinSubset (n : Nat) where
  mem : Fin n → Bool

namespace FinSubset

variable {n : Nat}

@[ext]
theorem ext {A B : FinSubset n} (h : ∀ i : Fin n, A.mem i = B.mem i) : A = B := by
  cases A; cases B; congr; funext i; exact h i

instance : DecidableEq (FinSubset n) := fun A B =>
  if h : ∀ i : Fin n, A.mem i = B.mem i then
    isTrue (FinSubset.ext h)
  else
    isFalse (fun heq => h (fun i => by rw [heq]))

/-- Empty subset `∅`. -/
def empty : FinSubset n := ⟨fun _ => false⟩

/-- Full ground set `E = Fin n`. -/
def univ : FinSubset n := ⟨fun _ => true⟩

/-- Singleton subset `{e}`. -/
def singleton (e : Fin n) : FinSubset n := ⟨fun x => decide (x = e)⟩

/-- Insert element `e` into `A`. -/
def insert (e : Fin n) (A : FinSubset n) : FinSubset n :=
  ⟨fun x => if x = e then true else A.mem x⟩

/-- Remove element `e` from `A`. -/
def erase (e : Fin n) (A : FinSubset n) : FinSubset n :=
  ⟨fun x => if x = e then false else A.mem x⟩

/-- Union `A ∪ B`. -/
def union (A B : FinSubset n) : FinSubset n :=
  ⟨fun x => A.mem x || B.mem x⟩

/-- Intersection `A ∩ B`. -/
def inter (A B : FinSubset n) : FinSubset n :=
  ⟨fun x => A.mem x && B.mem x⟩

/-- Set difference `A \ B`. -/
def sdiff (A B : FinSubset n) : FinSubset n :=
  ⟨fun x => A.mem x && !B.mem x⟩

/-- Complement `E \ A`. -/
def compl (A : FinSubset n) : FinSubset n :=
  ⟨fun x => !A.mem x⟩

/-- Subset relation `A ⊆ B`. -/
def Subset (A B : FinSubset n) : Prop :=
  ∀ x : Fin n, A.mem x = true → B.mem x = true

/-- Computable Boolean subset check. -/
def subsetBool (A B : FinSubset n) : Bool :=
  (finList n).all (fun x => !A.mem x || B.mem x)

theorem subsetBool_eq_true_iff (A B : FinSubset n) :
    subsetBool A B = true ↔ Subset A B := by
  unfold subsetBool Subset
  rw [List.all_eq_true]
  constructor
  · intro h x hx
    have h1 := h x (mem_finList x)
    rw [hx] at h1
    simpa using h1
  · intro h x _
    cases hx : A.mem x with
    | false => rfl
    | true =>
      have hb := h x hx
      rw [hb]; rfl

instance decidableSubset (A B : FinSubset n) : Decidable (Subset A B) :=
  if h : subsetBool A B = true then
    isTrue ((subsetBool_eq_true_iff A B).mp h)
  else
    isFalse (fun hsub => h ((subsetBool_eq_true_iff A B).mpr hsub))

/-! ### Membership Simp Lemmas -/

@[simp] theorem mem_empty (x : Fin n) : (empty : FinSubset n).mem x = false := rfl
@[simp] theorem mem_univ (x : Fin n) : (univ : FinSubset n).mem x = true := rfl
@[simp] theorem mem_singleton (e x : Fin n) : (singleton e).mem x = decide (x = e) := rfl

@[simp] theorem mem_insert (e : Fin n) (A : FinSubset n) (x : Fin n) :
    (insert e A).mem x = if x = e then true else A.mem x := rfl

theorem mem_insert_self (e : Fin n) (A : FinSubset n) : (insert e A).mem e = true := by
  simp [insert]

theorem mem_insert_of_ne {e x : Fin n} (h : x ≠ e) (A : FinSubset n) :
    (insert e A).mem x = A.mem x := by
  simp [insert, h]

theorem mem_insert_iff (e : Fin n) (A : FinSubset n) (x : Fin n) :
    (insert e A).mem x = true ↔ x = e ∨ A.mem x = true := by
  simp only [mem_insert]
  split
  · next h => simp [h]
  · next h => simp [h]

@[simp] theorem mem_erase (e : Fin n) (A : FinSubset n) (x : Fin n) :
    (erase e A).mem x = if x = e then false else A.mem x := rfl

theorem mem_erase_self (e : Fin n) (A : FinSubset n) : (erase e A).mem e = false := by
  simp [erase]

theorem mem_erase_of_ne {e x : Fin n} (h : x ≠ e) (A : FinSubset n) :
    (erase e A).mem x = A.mem x := by
  simp [erase, h]

theorem mem_erase_iff (e : Fin n) (A : FinSubset n) (x : Fin n) :
    (erase e A).mem x = true ↔ x ≠ e ∧ A.mem x = true := by
  simp only [mem_erase]
  split
  · next h => simp [h]
  · next h => simp [h]

@[simp] theorem mem_union (A B : FinSubset n) (x : Fin n) :
    (union A B).mem x = (A.mem x || B.mem x) := rfl

theorem mem_union_iff (A B : FinSubset n) (x : Fin n) :
    (union A B).mem x = true ↔ A.mem x = true ∨ B.mem x = true := by
  simp [union]

@[simp] theorem mem_inter (A B : FinSubset n) (x : Fin n) :
    (inter A B).mem x = (A.mem x && B.mem x) := rfl

theorem mem_inter_iff (A B : FinSubset n) (x : Fin n) :
    (inter A B).mem x = true ↔ A.mem x = true ∧ B.mem x = true := by
  simp [inter]

@[simp] theorem mem_sdiff (A B : FinSubset n) (x : Fin n) :
    (sdiff A B).mem x = (A.mem x && !B.mem x) := rfl

theorem mem_sdiff_iff (A B : FinSubset n) (x : Fin n) :
    (sdiff A B).mem x = true ↔ A.mem x = true ∧ B.mem x = false := by
  simp [sdiff]

@[simp] theorem mem_compl (A : FinSubset n) (x : Fin n) :
    (compl A).mem x = !A.mem x := rfl

theorem mem_compl_iff (A : FinSubset n) (x : Fin n) :
    (compl A).mem x = true ↔ A.mem x = false := by
  simp [compl]

/-! ### Set Algebra Laws -/

theorem subset_refl (A : FinSubset n) : Subset A A := fun _ h => h

theorem subset_trans {A B C : FinSubset n} (h1 : Subset A B) (h2 : Subset B C) : Subset A C :=
  fun x hx => h2 x (h1 x hx)

theorem subset_antisymm {A B : FinSubset n} (h1 : Subset A B) (h2 : Subset B A) : A = B := by
  ext x
  cases hxA : A.mem x <;> cases hxB : B.mem x
  · rfl
  · have := h2 x hxB; rw [hxA] at this; exact absurd this (by decide)
  · have := h1 x hxA; rw [hxB] at this; exact absurd this (by decide)
  · rfl

theorem empty_subset (A : FinSubset n) : Subset empty A := fun _ h => by simp at h

theorem subset_univ (A : FinSubset n) : Subset A univ := fun _ _ => rfl

theorem subset_insert (e : Fin n) (A : FinSubset n) : Subset A (insert e A) := by
  intro x hx; rw [mem_insert_iff]; exact Or.inr hx

theorem erase_subset (e : Fin n) (A : FinSubset n) : Subset (erase e A) A := by
  intro x hx; exact ((mem_erase_iff e A x).mp hx).2

theorem insert_subset_iff {e : Fin n} {A B : FinSubset n} :
    Subset (insert e A) B ↔ B.mem e = true ∧ Subset A B := by
  constructor
  · intro h
    exact ⟨h e (mem_insert_self e A), subset_trans (subset_insert e A) h⟩
  · rintro ⟨he, hAB⟩ x hx
    rcases (mem_insert_iff e A x).mp hx with rfl | hxA
    · exact he
    · exact hAB x hxA

theorem insert_erase_of_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = true) :
    insert e (erase e A) = A := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem erase_insert_of_not_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = false) :
    erase e (insert e A) = A := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem insert_eq_of_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = true) :
    insert e A = A := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem erase_eq_of_not_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = false) :
    erase e A = A := by
  ext x
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem insert_comm (a b : Fin n) (A : FinSubset n) :
    insert a (insert b A) = insert b (insert a A) := by
  ext x; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]

theorem erase_comm (a b : Fin n) (A : FinSubset n) :
    erase a (erase b A) = erase b (erase a A) := by
  ext x; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]

theorem union_comm (A B : FinSubset n) : union A B = union B A := by
  ext x; simp [Bool.or_comm]

theorem union_assoc (A B C : FinSubset n) : union (union A B) C = union A (union B C) := by
  ext x; simp [Bool.or_assoc]

theorem inter_comm (A B : FinSubset n) : inter A B = inter B A := by
  ext x; simp [Bool.and_comm]

theorem inter_assoc (A B C : FinSubset n) : inter (inter A B) C = inter A (inter B C) := by
  ext x; simp [Bool.and_assoc]

theorem union_empty (A : FinSubset n) : union A empty = A := by
  ext x; simp

theorem empty_union (A : FinSubset n) : union empty A = A := by
  ext x; simp

theorem inter_empty (A : FinSubset n) : inter A empty = empty := by
  ext x; simp

theorem inter_univ (A : FinSubset n) : inter A univ = A := by
  ext x; simp

theorem subset_union_left (A B : FinSubset n) : Subset A (union A B) := by
  intro x hx; simp [hx]

theorem subset_union_right (A B : FinSubset n) : Subset B (union A B) := by
  intro x hx; simp [hx]

theorem inter_subset_left (A B : FinSubset n) : Subset (inter A B) A := by
  intro x hx; exact ((mem_inter_iff A B x).mp hx).1

theorem inter_subset_right (A B : FinSubset n) : Subset (inter A B) B := by
  intro x hx; exact ((mem_inter_iff A B x).mp hx).2

theorem sdiff_subset_left (A B : FinSubset n) : Subset (sdiff A B) A := by
  intro x hx; exact ((mem_sdiff_iff A B x).mp hx).1

theorem union_subset_iff {A B C : FinSubset n} :
    Subset (union A B) C ↔ Subset A C ∧ Subset B C := by
  constructor
  · intro h
    exact ⟨subset_trans (subset_union_left A B) h, subset_trans (subset_union_right A B) h⟩
  · rintro ⟨hA, hB⟩ x hx
    rcases (mem_union_iff A B x).mp hx with hxA | hxB
    · exact hA x hxA
    · exact hB x hxB

theorem subset_inter_iff {A B C : FinSubset n} :
    Subset A (inter B C) ↔ Subset A B ∧ Subset A C := by
  constructor
  · intro h
    exact ⟨subset_trans h (inter_subset_left B C), subset_trans h (inter_subset_right B C)⟩
  · rintro ⟨hB, hC⟩ x hx
    rw [mem_inter_iff]; exact ⟨hB x hx, hC x hx⟩

theorem union_eq_left_of_subset {A B : FinSubset n} (h : Subset B A) : union A B = A := by
  ext x; simp only [mem_union]
  cases hxA : A.mem x <;> cases hxB : B.mem x
  · rfl
  · have := h x hxB; rw [hxA] at this; exact absurd this (by decide)
  · rfl
  · rfl

theorem inter_eq_right_of_subset {A B : FinSubset n} (h : Subset B A) : inter A B = B := by
  ext x; simp only [mem_inter]
  cases hxA : A.mem x <;> cases hxB : B.mem x
  · rfl
  · have := h x hxB; rw [hxA] at this; exact absurd this (by decide)
  · rfl
  · rfl

theorem compl_compl (A : FinSubset n) : compl (compl A) = A := by
  ext x; simp

theorem compl_empty : (compl (empty : FinSubset n)) = univ := by
  ext x; simp

theorem compl_univ : (compl (univ : FinSubset n)) = empty := by
  ext x; simp

theorem compl_union (A B : FinSubset n) : compl (union A B) = inter (compl A) (compl B) := by
  ext x; simp only [mem_compl, mem_union, mem_inter]; cases A.mem x <;> cases B.mem x <;> rfl

theorem compl_inter (A B : FinSubset n) : compl (inter A B) = union (compl A) (compl B) := by
  ext x; simp only [mem_compl, mem_inter, mem_union]; cases A.mem x <;> cases B.mem x <;> rfl

theorem compl_subset_compl_iff {A B : FinSubset n} :
    Subset (compl B) (compl A) ↔ Subset A B := by
  constructor
  · intro h x hxA
    cases hxB : B.mem x with
    | true => rfl
    | false =>
      have h1 : (compl B).mem x = true := by simp [hxB]
      have h2 := h x h1
      simp [hxA] at h2
  · intro h x hxB
    cases hxA : A.mem x with
    | false => simp [hxA]
    | true =>
      have h1 := h x hxA
      simp [h1] at hxB

theorem union_compl_self (A : FinSubset n) : union A (compl A) = univ := by
  ext x; simp only [mem_union, mem_compl, mem_univ]; cases A.mem x <;> rfl

theorem inter_compl_self (A : FinSubset n) : inter A (compl A) = empty := by
  ext x; simp only [mem_inter, mem_compl, mem_empty]; cases A.mem x <;> rfl

theorem sdiff_eq_inter_compl (A B : FinSubset n) : sdiff A B = inter A (compl B) := by
  ext x; rfl

theorem union_sdiff_of_subset {A B : FinSubset n} (h : Subset A B) :
    union A (sdiff B A) = B := by
  ext x; simp only [mem_union, mem_sdiff]
  cases hxA : A.mem x <;> cases hxB : B.mem x
  · rfl
  · rfl
  · have := h x hxA; rw [hxB] at this; exact absurd this (by decide)
  · rfl

theorem insert_union_left (e : Fin n) (A B : FinSubset n) :
    union (insert e A) B = insert e (union A B) := by
  ext x; by_cases hx : x = e <;> simp [hx]

theorem insert_union_right (e : Fin n) (A B : FinSubset n) :
    union A (insert e B) = insert e (union A B) := by
  ext x; by_cases hx : x = e <;> simp [hx]

theorem inter_union_distrib_left (A B C : FinSubset n) :
    inter A (union B C) = union (inter A B) (inter A C) := by
  ext x; simp only [mem_inter, mem_union]; cases A.mem x <;> cases B.mem x <;> cases C.mem x <;> rfl

/-! ## 3. Cardinality & Exact Counting Identities -/

/-- Cardinality of a finite subset of `Fin n`. -/
def card (A : FinSubset n) : Nat :=
  (finList n).countP A.mem

private theorem countP_mono {α : Type u} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | a :: xs, h => by
    have ih := countP_mono p q xs (fun x hx => h x (List.Mem.tail _ hx))
    simp only [List.countP_cons]
    cases hp : p a with
    | false =>
      cases hq : q a with
      | false => exact ih
      | true => exact Nat.le_succ_of_le ih
    | true =>
      have hq := h a (List.Mem.head _) hp
      rw [hq]
      exact Nat.succ_le_succ ih

private theorem countP_lt_of_mono_of_exists {α : Type u} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => nomatch hx
  | a :: xs, hmono, ⟨x, hx, hqx, hpx⟩ => by
    simp only [List.countP_cons]
    cases hx with
    | head =>
      rw [hpx, hqx]
      have ih := countP_mono p q xs (fun y hy => hmono y (List.Mem.tail _ hy))
      exact Nat.lt_succ_of_le ih
    | tail _ hx' =>
      have ih := countP_lt_of_mono_of_exists p q xs
        (fun y hy => hmono y (List.Mem.tail _ hy)) ⟨x, hx', hqx, hpx⟩
      cases hp : p a with
      | false =>
        cases hq : q a with
        | false => exact ih
        | true => exact Nat.lt_succ_of_lt ih
      | true =>
        have hq := hmono a (List.Mem.head _) hp
        rw [hq]
        exact Nat.succ_lt_succ ih

private theorem countP_union_add_inter {α : Type u} (p q : α → Bool) :
    ∀ (l : List α),
      l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
      l.countP p + l.countP q
  | [] => rfl
  | a :: xs => by
    have ih := countP_union_add_inter p q xs
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem countP_compl {α : Type u} (p : α → Bool) :
    ∀ (l : List α), l.countP (fun x => !p x) + l.countP p = l.length
  | [] => rfl
  | a :: xs => by
    have ih := countP_compl p xs
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem countP_sdiff_add_inter {α : Type u} (p q : α → Bool) :
    ∀ (l : List α),
      l.countP (fun x => p x && !q x) + l.countP (fun x => p x && q x) =
      l.countP p
  | [] => rfl
  | a :: xs => by
    have ih := countP_sdiff_add_inter p q xs
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem countP_congr_mem {α : Type u} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.countP p = l.countP q
  | [], _ => rfl
  | a :: xs, h => by
    simp only [List.countP_cons, h a (List.Mem.head _)]
    rw [countP_congr_mem xs (fun x hx => h x (List.Mem.tail _ hx))]

private theorem countP_update_true {α : Type u} [DecidableEq α] (p : α → Bool) (e : α) :
    ∀ (l : List α), l.Nodup → e ∈ l → p e = false →
      l.countP (fun x => if x = e then true else p x) = l.countP p + 1
  | [], _, hmem, _ => nomatch hmem
  | a :: xs, hnd, hmem, hpe => by
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    cases hmem with
    | head =>
      simp only [↓reduceIte, hpe, Bool.false_eq_true]
      have heq : xs.countP (fun x => if x = e then true else p x) = xs.countP p := by
        apply countP_congr_mem
        intro x hx
        have hne : x ≠ e := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      rw [heq]
    | tail _ hmem' =>
      have hne : a ≠ e := fun h => hnd.1 (h ▸ hmem')
      simp only [hne, ↓reduceIte]
      have ih := countP_update_true p e xs hnd.2 hmem' hpe
      rw [ih]
      cases p a <;> simp <;> omega

private theorem countP_update_false {α : Type u} [DecidableEq α] (p : α → Bool) (e : α) :
    ∀ (l : List α), l.Nodup → e ∈ l → p e = true →
      l.countP (fun x => if x = e then false else p x) + 1 = l.countP p
  | [], _, hmem, _ => nomatch hmem
  | a :: xs, hnd, hmem, hpe => by
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    cases hmem with
    | head =>
      simp only [↓reduceIte, hpe, Bool.false_eq_true]
      have heq : xs.countP (fun x => if x = e then false else p x) = xs.countP p := by
        apply countP_congr_mem
        intro x hx
        have hne : x ≠ e := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      rw [heq]
    | tail _ hmem' =>
      have hne : a ≠ e := fun h => hnd.1 (h ▸ hmem')
      simp only [hne, ↓reduceIte]
      have ih := countP_update_false p e xs hnd.2 hmem' hpe
      cases p a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem exists_mem_of_countP_pos {α : Type u} (p : α → Bool) :
    ∀ (l : List α), 0 < l.countP p → ∃ x ∈ l, p x = true
  | [], h => absurd h (Nat.not_lt_zero _)
  | a :: xs, h => by
    simp only [List.countP_cons] at h
    cases hp : p a with
    | true => exact ⟨a, List.Mem.head _, hp⟩
    | false =>
      rw [hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨x, hx, hpx⟩ := exists_mem_of_countP_pos p xs h
      exact ⟨x, List.Mem.tail _ hx, hpx⟩

private theorem countP_eq_zero_iff_mem {α : Type u} (p : α → Bool) :
    ∀ (l : List α), l.countP p = 0 ↔ ∀ x ∈ l, p x = false
  | [] => by simp
  | a :: xs => by
    simp only [List.countP_cons]
    cases hp : p a with
    | true =>
      simp only [↓reduceIte]
      constructor
      · intro h; exact absurd h (Nat.succ_ne_zero _)
      · intro h; have := h a (List.Mem.head _); rw [hp] at this; exact absurd this (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [countP_eq_zero_iff_mem p xs]
      constructor
      · intro h x hx
        cases hx with
        | head => exact hp
        | tail _ hx' => exact h x hx'
      · intro h x hx
        exact h x (List.Mem.tail _ hx)

@[simp] theorem card_empty : card (empty : FinSubset n) = 0 := by
  unfold card
  exact (countP_eq_zero_iff_mem _ (finList n)).mpr (fun _ _ => rfl)

@[simp] theorem card_univ : card (univ : FinSubset n) = n := by
  unfold card
  have h := countP_compl (fun _ : Fin n => false) (finList n)
  have h0 : (finList n).countP (fun _ => false) = 0 :=
    (countP_eq_zero_iff_mem _ (finList n)).mpr (fun _ _ => rfl)
  rw [h0, Nat.add_zero, finList_length] at h
  exact h

theorem card_compl (A : FinSubset n) : card (compl A) + card A = n := by
  unfold card compl
  have h := countP_compl A.mem (finList n)
  rw [finList_length] at h
  exact h

theorem card_le_n (A : FinSubset n) : card A ≤ n := by
  have h := card_compl A
  omega

theorem card_eq_zero_iff (A : FinSubset n) : card A = 0 ↔ A = empty := by
  unfold card
  rw [countP_eq_zero_iff_mem]
  constructor
  · intro h; ext x; exact h x (mem_finList x)
  · intro h x _; rw [h]; rfl

theorem card_insert_of_not_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = false) :
    card (insert e A) = card A + 1 :=
  countP_update_true A.mem e (finList n) (finList_nodup n) (mem_finList e) h

theorem card_insert_of_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = true) :
    card (insert e A) = card A := by
  rw [insert_eq_of_mem h]

theorem card_insert_le (e : Fin n) (A : FinSubset n) : card (insert e A) ≤ card A + 1 := by
  cases h : A.mem e with
  | true => rw [card_insert_of_mem h]; exact Nat.le_succ _
  | false => rw [card_insert_of_not_mem h]; exact Nat.le_refl _

theorem card_erase_of_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = true) :
    card (erase e A) + 1 = card A :=
  countP_update_false A.mem e (finList n) (finList_nodup n) (mem_finList e) h

theorem card_erase_of_not_mem {e : Fin n} {A : FinSubset n} (h : A.mem e = false) :
    card (erase e A) = card A := by
  rw [erase_eq_of_not_mem h]

theorem card_singleton (e : Fin n) : card (singleton e) = 1 := by
  have h : singleton e = insert e empty := by
    ext x; by_cases hx : x = e <;> simp [hx]
  rw [h, card_insert_of_not_mem (mem_empty e), card_empty]

theorem card_mono {A B : FinSubset n} (h : Subset A B) : card A ≤ card B :=
  countP_mono A.mem B.mem (finList n) (fun x _ hx => h x hx)

theorem card_lt_of_ssubset {A B : FinSubset n} (hsub : Subset A B) (hne : A ≠ B) :
    card A < card B := by
  have hnot : ¬ ∀ x : Fin n, A.mem x = B.mem x := fun hall => hne (FinSubset.ext hall)
  obtain ⟨e, he⟩ := exists_of_not_forall_fin hnot
  cases hA : A.mem e with
  | true =>
    have hB := hsub e hA
    rw [hA, hB] at he
    exact absurd rfl he
  | false =>
    cases hB : B.mem e with
    | false => rw [hA, hB] at he; exact absurd rfl he
    | true =>
      exact countP_lt_of_mono_of_exists A.mem B.mem (finList n)
        (fun x _ hx => hsub x hx) ⟨e, mem_finList e, hB, hA⟩

theorem eq_of_subset_of_card_le {A B : FinSubset n} (hsub : Subset A B)
    (hcard : card B ≤ card A) : A = B := by
  if heq : A = B then
    exact heq
  else
    have hlt := card_lt_of_ssubset hsub heq
    omega

theorem card_union_add_card_inter (A B : FinSubset n) :
    card (union A B) + card (inter A B) = card A + card B :=
  countP_union_add_inter A.mem B.mem (finList n)

theorem card_sdiff_add_card_inter (A B : FinSubset n) :
    card (sdiff A B) + card (inter A B) = card A :=
  countP_sdiff_add_inter A.mem B.mem (finList n)

theorem card_sdiff_of_subset {A B : FinSubset n} (h : Subset A B) :
    card (sdiff B A) + card A = card B := by
  have h1 := card_sdiff_add_card_inter B A
  rw [inter_eq_right_of_subset h] at h1
  exact h1

theorem exists_mem_of_card_pos {A : FinSubset n} (h : 0 < card A) :
    ∃ e : Fin n, A.mem e = true := by
  obtain ⟨e, _, he⟩ := exists_mem_of_countP_pos A.mem (finList n) h
  exact ⟨e, he⟩

theorem exists_mem_sdiff_of_card_lt {A B : FinSubset n} (h : card A < card B) :
    ∃ e : Fin n, B.mem e = true ∧ A.mem e = false := by
  have hsd := card_sdiff_add_card_inter B A
  have hint : card (inter B A) ≤ card A := card_mono (inter_subset_right B A)
  have hpos : 0 < card (sdiff B A) := by omega
  obtain ⟨e, he⟩ := exists_mem_of_card_pos hpos
  exact ⟨e, (mem_sdiff_iff B A e).mp he⟩

/-! ## 4. Exhaustive Enumeration of All Subsets -/

/-- Build all subsets supported on elements of `l`. -/
def subsetsOfList {n : Nat} : List (Fin n) → List (FinSubset n)
  | [] => [empty]
  | e :: xs =>
    let rest := subsetsOfList xs
    rest ++ rest.map (insert e)

/-- Exhaustive list of all `2^n` subsets of `Fin n`. -/
def allSubsets (n : Nat) : List (FinSubset n) :=
  subsetsOfList (finList n)

private theorem mem_subsetsOfList {n : Nat} :
    ∀ (l : List (Fin n)) (A : FinSubset n),
      (∀ x : Fin n, A.mem x = true → x ∈ l) → A ∈ subsetsOfList l
  | [], A, hsupp => by
    have hA : A = empty := by
      ext x
      cases hx : A.mem x with
      | false => rfl
      | true => exact nomatch hsupp x hx
    subst hA
    exact List.Mem.head _
  | e :: xs, A, hsupp => by
    simp only [subsetsOfList, List.mem_append, List.mem_map]
    cases he : A.mem e with
    | false =>
      left
      apply mem_subsetsOfList xs A
      intro x hx
      cases hsupp x hx with
      | head => rw [hx] at he; exact absurd he (by decide)
      | tail _ hmem => exact hmem
    | true =>
      right
      refine ⟨erase e A, ?_, insert_erase_of_mem he⟩
      apply mem_subsetsOfList xs (erase e A)
      intro x hx
      obtain ⟨hne, hxA⟩ := (mem_erase_iff e A x).mp hx
      cases hsupp x hxA with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hmem

theorem mem_allSubsets {n : Nat} (A : FinSubset n) : A ∈ allSubsets n :=
  mem_subsetsOfList (finList n) A (fun x _ => mem_finList x)

/-- Constructive decidability of `∀ A : FinSubset n, p A`. -/
instance decidableForallSubset {n : Nat} (p : FinSubset n → Prop) [DecidablePred p] :
    Decidable (∀ A : FinSubset n, p A) :=
  if h : ∀ A ∈ allSubsets n, p A then
    isTrue (fun A => h A (mem_allSubsets A))
  else
    isFalse (fun hall => h (fun A _ => hall A))

/-- Constructive decidability of `∃ A : FinSubset n, p A`. -/
instance decidableExistsSubset {n : Nat} (p : FinSubset n → Prop) [DecidablePred p] :
    Decidable (∃ A : FinSubset n, p A) :=
  if h : ∃ A ∈ allSubsets n, p A then
    isTrue (let ⟨A, _, hA⟩ := h; ⟨A, hA⟩)
  else
    isFalse (fun ⟨A, hA⟩ => h ⟨A, mem_allSubsets A, hA⟩)

/-! ## 5. Exact Integer Weight Sums -/

/-- Sum of integer weights `w` over a list of elements. -/
def listWeightSum {n : Nat} (w : Fin n → Int) : List (Fin n) → Int
  | [] => 0
  | x :: xs => w x + listWeightSum w xs

/-- Sum of integer weights `w` over a subset `A : FinSubset n`. -/
def weightSum {n : Nat} (w : Fin n → Int) (A : FinSubset n) : Int :=
  listWeightSum w ((finList n).filter A.mem)

theorem listWeightSum_nil {n : Nat} (w : Fin n → Int) : listWeightSum w [] = 0 := rfl

theorem listWeightSum_cons {n : Nat} (w : Fin n → Int) (x : Fin n) (xs : List (Fin n)) :
    listWeightSum w (x :: xs) = w x + listWeightSum w xs := rfl

theorem listWeightSum_append {n : Nat} (w : Fin n → Int) (l₁ l₂ : List (Fin n)) :
    listWeightSum w (l₁ ++ l₂) = listWeightSum w l₁ + listWeightSum w l₂ := by
  induction l₁ with
  | nil => simp [listWeightSum]
  | cons x xs ih => simp [listWeightSum, ih, Int.add_assoc]

theorem listWeightSum_neg {n : Nat} (w : Fin n → Int) (l : List (Fin n)) :
    listWeightSum (fun x => -(w x)) l = -(listWeightSum w l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listWeightSum_cons, ih]
    omega

theorem listWeightSum_le_of_pointwise {n : Nat} (w : Fin n → Int) :
    ∀ (l₁ l₂ : List (Fin n)), l₁.length = l₂.length →
      (∀ i : Nat, (h1 : i < l₁.length) → (h2 : i < l₂.length) → w l₁[i] ≤ w l₂[i]) →
      listWeightSum w l₁ ≤ listWeightSum w l₂
  | [], [], _, _ => Int.le_refl 0
  | a :: xs, b :: ys, hlen, hpw => by
    have h0 : w a ≤ w b := hpw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have htail : listWeightSum w xs ≤ listWeightSum w ys :=
      listWeightSum_le_of_pointwise w xs ys (Nat.succ.inj hlen)
        (fun i h1 h2 => hpw (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    simp only [listWeightSum_cons]
    omega

theorem listWeightSum_perm {n : Nat} (w : Fin n → Int) {l₁ l₂ : List (Fin n)}
    (h : l₁.Perm l₂) : listWeightSum w l₁ = listWeightSum w l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listWeightSum_cons, ih]
  | swap x y l => simp [listWeightSum_cons]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem weightSum_empty {n : Nat} (w : Fin n → Int) :
    weightSum w (empty : FinSubset n) = 0 := by
  unfold weightSum
  have h : (finList n).filter (empty : FinSubset n).mem = [] := by
    rw [List.filter_eq_nil_iff]
    intro x _; simp
  rw [h]; rfl

theorem weightSum_neg {n : Nat} (w : Fin n → Int) (A : FinSubset n) :
    weightSum (fun x => -(w x)) A = -(weightSum w A) :=
  listWeightSum_neg w ((finList n).filter A.mem)

private theorem listWeightSum_filter_update_true {n : Nat} (w : Fin n → Int)
    (p : Fin n → Bool) (e : Fin n) :
    ∀ (l : List (Fin n)), l.Nodup → e ∈ l → p e = false →
      listWeightSum w (l.filter (fun x => if x = e then true else p x)) =
      w e + listWeightSum w (l.filter p)
  | [], _, hmem, _ => nomatch hmem
  | a :: xs, hnd, hmem, hpe => by
    rw [List.nodup_cons] at hnd
    cases hmem with
    | head =>
      have hfilt : xs.filter (fun x => if x = e then true else p x) = xs.filter p := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ e := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      simp only [List.filter_cons, ↓reduceIte, hpe, Bool.false_eq_true, listWeightSum_cons]
      rw [hfilt]
    | tail _ hmem' =>
      have hne : a ≠ e := fun h => hnd.1 (h ▸ hmem')
      have ih := listWeightSum_filter_update_true w p e xs hnd.2 hmem' hpe
      simp only [List.filter_cons, hne, ↓reduceIte]
      cases hp : p a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih
      | true =>
        simp only [↓reduceIte, listWeightSum_cons, ih]
        omega

theorem weightSum_insert_of_not_mem {n : Nat} (w : Fin n → Int) {e : Fin n}
    {A : FinSubset n} (h : A.mem e = false) :
    weightSum w (insert e A) = w e + weightSum w A :=
  listWeightSum_filter_update_true w A.mem e (finList n) (finList_nodup n) (mem_finList e) h

theorem weightSum_erase_of_mem {n : Nat} (w : Fin n → Int) {e : Fin n}
    {A : FinSubset n} (h : A.mem e = true) :
    w e + weightSum w (erase e A) = weightSum w A := by
  have h1 := weightSum_insert_of_not_mem w (e := e) (A := erase e A) (mem_erase_self e A)
  rw [insert_erase_of_mem h] at h1
  exact h1.symm

/-- Constructive extraction of a permutation bringing any member to the head. -/
theorem exists_perm_cons_of_mem {α : Type u} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ l' : List α, l.Perm (a :: l')
  | _ :: xs, List.Mem.head _ => ⟨xs, List.Perm.refl _⟩
  | y :: xs, List.Mem.tail _ h => by
    obtain ⟨l', hl'⟩ := exists_perm_cons_of_mem h
    exact ⟨y :: l', (hl'.cons y).trans (List.Perm.swap a y l')⟩

/-- Constructive permutation equivalence for duplicate-free lists with `[DecidableEq α]`. -/
theorem perm_of_nodup_mem_iff {α : Type u} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, hiff => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons y ys => exact absurd ((hiff y).mpr (List.Mem.head ys)) (by simp)
  | x :: xs, l₂, h1, h2, hiff => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp h1).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx2 : x ∈ l₂ := (hiff x).mp (List.Mem.head xs)
    obtain ⟨l', hperm2⟩ := exists_perm_cons_of_mem hx2
    have hxl'_nd : (x :: l').Nodup := hperm2.nodup_iff.mp h2
    have hx_not_l' : x ∉ l' := (List.nodup_cons.mp hxl'_nd).1
    have hl'_nd : l'.Nodup := (List.nodup_cons.mp hxl'_nd).2
    have hiff' : ∀ y, y ∈ xs ↔ y ∈ l' := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        exact ⟨fun h => absurd h hx_not, fun h => absurd h hx_not_l'⟩
      · constructor
        · intro hy
          have hmem : y ∈ x :: l' := hperm2.mem_iff.mp ((hiff y).mp (List.Mem.tail x hy))
          cases hmem with
          | head => exact absurd rfl hyx
          | tail _ h => exact h
        · intro hy
          have hmem : y ∈ x :: xs := (hiff y).mpr (hperm2.mem_iff.mpr (List.Mem.tail x hy))
          cases hmem with
          | head => exact absurd rfl hyx
          | tail _ h => exact h
    exact ((perm_of_nodup_mem_iff hxs_nd hl'_nd hiff').cons x).trans hperm2.symm

/-- Choice-free `BEq` reflexivity for `Fin n`. -/
theorem fin_beq_self {n : Nat} (a : Fin n) : (a == a) = true :=
  decide_eq_true rfl

/-- Choice-free `BEq` inequality for `Fin n`. -/
theorem fin_beq_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

/-- Constructive `idxOf` bound implies list membership (choice-free). -/
theorem mem_of_idxOf_lt_length {α : Type u} [BEq α] [LawfulBEq α] (a : α) :
    ∀ {l : List α}, l.idxOf a < l.length → a ∈ l
  | [], h => absurd h (Nat.not_lt_zero _)
  | x :: xs, h => by
    cases hbx : (x == a) with
    | true =>
      rw [eq_of_beq hbx]
      exact List.Mem.head xs
    | false =>
      have h' : xs.idxOf a + 1 < xs.length + 1 := by
        simpa only [List.idxOf_cons, List.length_cons, hbx, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] using h
      exact List.Mem.tail x (mem_of_idxOf_lt_length a (Nat.lt_of_succ_lt_succ h'))

theorem weightSum_eq_listWeightSum_of_perm {n : Nat} (w : Fin n → Int) (A : FinSubset n)
    {l : List (Fin n)} (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ A.mem x = true) :
    weightSum w A = listWeightSum w l := by
  unfold weightSum
  apply listWeightSum_perm
  apply perm_of_nodup_mem_iff ((finList_nodup n).filter A.mem) hnd
  intro x
  rw [List.mem_filter, hmem x]
  exact ⟨fun h => h.2, fun h => ⟨mem_finList x, h⟩⟩

theorem weightSum_mono_of_nonneg {n : Nat} {w : Fin n → Int} (hw : ∀ x, 0 ≤ w x)
    {A B : FinSubset n} (hsub : Subset A B) : weightSum w A ≤ weightSum w B := by
  have haux : ∀ (l : List (Fin n)),
      listWeightSum w (l.filter A.mem) ≤ listWeightSum w (l.filter B.mem) := by
    intro l
    induction l with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hA : A.mem x with
      | false =>
        cases hB : B.mem x with
        | false => simpa using ih
        | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, listWeightSum_cons]
          have hwx := hw x
          omega
      | true =>
        have hB := hsub x hA
        rw [hB]
        simp only [↓reduceIte, listWeightSum_cons]
        omega
  exact haux (finList n)

theorem weightSum_const {n : Nat} (c : Int) (A : FinSubset n) :
    weightSum (fun _ => c) A = Int.ofNat (card A) * c := by
  unfold weightSum card
  have haux : ∀ (l : List (Fin n)),
      listWeightSum (fun _ => c) (l.filter A.mem) = Int.ofNat (l.countP A.mem) * c := by
    intro l
    induction l with
    | nil => simp [listWeightSum]
    | cons x xs ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases A.mem x with
      | false => simpa using ih
      | true =>
        simp only [↓reduceIte, listWeightSum_cons, ih]
        have hnat : Int.ofNat (xs.countP A.mem + 1) = Int.ofNat (xs.countP A.mem) + 1 := rfl
        rw [hnat, Int.add_mul, Int.one_mul, Int.add_comm]
  exact haux (finList n)

theorem weightSum_union_disjoint {n : Nat} (w : Fin n → Int) {A B : FinSubset n}
    (hdisj : inter A B = empty) :
    weightSum w (union A B) = weightSum w A + weightSum w B := by
  unfold weightSum
  have haux : ∀ (l : List (Fin n)),
      listWeightSum w (l.filter (union A B).mem) =
      listWeightSum w (l.filter A.mem) + listWeightSum w (l.filter B.mem) := by
    intro l
    induction l with
    | nil => simp [listWeightSum]
    | cons x xs ih =>
      simp only [List.filter_cons]
      have hunion : (union A B).mem x = (A.mem x || B.mem x) := rfl
      rw [hunion]
      cases hA : A.mem x with
      | false =>
        cases hB : B.mem x with
        | false => simp [ih]
        | true =>
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, listWeightSum_cons, ih]
          omega
      | true =>
        cases hB : B.mem x with
        | false =>
          simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, listWeightSum_cons, ih]
          omega
        | true =>
          have h0 : (inter A B).mem x = false := by rw [hdisj]; rfl
          simp [mem_inter, hA, hB] at h0
  exact haux (finList n)

end FinSubset

end UniversalMatroid
