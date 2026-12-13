-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ExtremalSetTheory/BitSet.lean
  Choice-free Init-only foundations:
  - Factorials, binomial coefficients, Pascal identities, and unimodality
  - Bitmask representation of subsets of [n] = {0, ..., n - 1}
  - Layer enumeration and exact cardinality equalities
-/

namespace ExtremalSetTheory

/-- Standard factorial on natural numbers. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Binomial coefficient C(n, k) via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have hlt : n < k := Nat.lt_of_succ_lt_succ h
    rw [choose_succ_succ, choose_eq_zero_of_lt hlt, choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [choose_succ_succ, choose_zero_right, choose_one_right n]
    omega

/-- Pure-Nat factorial identity: C(n, k) * (k! * (n - k)!) = n! for k <= n. -/
theorem choose_mul_fact : ∀ n k : Nat, k ≤ n →
    choose n k * (fact k * fact (n - k)) = fact n
  | 0, 0, _ => by simp [choose, fact]
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [choose_zero_right, fact]
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    · subst hkn
      simp [choose_self, fact]
    · have hk : k ≤ n := by omega
      have hks : k + 1 ≤ n := by omega
      have ih1 := choose_mul_fact n k hk
      have ih2 := choose_mul_fact n (k + 1) hks
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [choose_succ_succ, hsub1, Nat.add_mul]
      have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
        rw [fact_succ k]
        calc
          choose n k * (((k + 1) * fact k) * fact (n - k))
              = (k + 1) * (choose n k * (fact k * fact (n - k))) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (k + 1) * fact n := by rw [ih1]
      have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
        rw [hsub2, fact_succ (n - (k + 1))]
        calc
          choose n (k + 1) * (fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1))))
              = (n - (k + 1) + 1) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ = (n - (k + 1) + 1) * fact n := by rw [ih2]
      rw [t1, t2, ← Nat.add_mul, fact_succ n]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [hsum]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  have hm := choose_mul_fact n k h
  have hp := fact_pos n
  rw [← hm] at hp
  exact Nat.pos_of_mul_pos_right hp

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact n (n - k) (Nat.sub_le n k)
  have h2 := choose_mul_fact n k h
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h1
  have hmul : choose n (n - k) * (fact k * fact (n - k)) =
              choose n k * (fact k * fact (n - k)) := by
    calc
      choose n (n - k) * (fact k * fact (n - k))
          = choose n (n - k) * (fact (n - k) * fact k) := by rw [Nat.mul_comm (fact k)]
      _ = fact n := h1
      _ = choose n k * (fact k * fact (n - k)) := h2.symm
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - k))) hmul

theorem succ_mul_choose_succ {n k : Nat} (h : k < n) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := choose_mul_fact n (k + 1) h
  have h2 := choose_mul_fact n k (Nat.le_of_lt h)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hmul : ((k + 1) * choose n (k + 1)) * (fact k * fact (n - (k + 1))) =
              ((n - k) * choose n k) * (fact k * fact (n - (k + 1))) := by
    calc
      ((k + 1) * choose n (k + 1)) * (fact k * fact (n - (k + 1)))
          = choose n (k + 1) * (((k + 1) * fact k) * fact (n - (k + 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1))) := by rw [← fact_succ k]
      _ = fact n := h1
      _ = choose n k * (fact k * fact (n - k)) := h2.symm
      _ = choose n k * (fact k * ((n - (k + 1) + 1) * fact (n - (k + 1)))) := by
            rw [hsub, fact_succ]
      _ = ((n - (k + 1) + 1) * choose n k) * (fact k * fact (n - (k + 1))) := by
            simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = ((n - k) * choose n k) * (fact k * fact (n - (k + 1))) := by rw [← hsub]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))) hmul

theorem choose_step_le {n k : Nat} (h : 2 * k + 1 ≤ n) :
    choose n k ≤ choose n (k + 1) := by
  have hkn : k < n := by omega
  have heq := succ_mul_choose_succ hkn
  have hle : (k + 1) * choose n k ≤ (n - k) * choose n k :=
    Nat.mul_le_mul_right (choose n k) (by omega)
  rw [← heq] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

theorem choose_step_ge {n k : Nat} (hkn : k < n) (h : n ≤ 2 * k + 1) :
    choose n (k + 1) ≤ choose n k := by
  have heq := succ_mul_choose_succ hkn
  have hle : (n - k) * choose n k ≤ (k + 1) * choose n k :=
    Nat.mul_le_mul_right (choose n k) (by omega)
  rw [← heq] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

theorem choose_mono_half {n : Nat} : ∀ {a b : Nat}, a ≤ b → b ≤ n / 2 →
    choose n a ≤ choose n b := by
  intro a b hab hb
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    have hstep : 2 * m + 1 ≤ n := by omega
    exact Nat.le_trans (ih (by omega)) (choose_step_le hstep)

theorem choose_anti_half {n : Nat} : ∀ {a b : Nat}, n / 2 ≤ a → a ≤ b →
    choose n b ≤ choose n a := by
  intro a b ha hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    have ham : a ≤ m := hm
    by_cases hmn : m < n
    · have hstep : n ≤ 2 * m + 1 := by omega
      exact Nat.le_trans (choose_step_ge hmn hstep) ih
    · rw [choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

/-- Unimodality: every binomial coefficient C(n, k) is bounded by the middle layer C(n, n/2). -/
theorem choose_le_middle (n k : Nat) : choose n k ≤ choose n (n / 2) := by
  by_cases h : k ≤ n / 2
  · exact choose_mono_half h (Nat.le_refl _)
  · exact choose_anti_half (Nat.le_refl _) (by omega)

/-- Inverse factorial dominance: (n/2)! * (n - n/2)! <= k! * (n - k)! for all k <= n. -/
theorem middle_fact_le {n k : Nat} (h : k ≤ n) :
    fact (n / 2) * fact (n - n / 2) ≤ fact k * fact (n - k) := by
  have h1 := choose_mul_fact n k h
  have h2 := choose_mul_fact n (n / 2) (Nat.div_le_self n 2)
  have hle := choose_le_middle n k
  have hmul : (fact (n / 2) * fact (n - n / 2)) * fact n ≤
              (fact k * fact (n - k)) * fact n := by
    calc
      (fact (n / 2) * fact (n - n / 2)) * fact n
          = (fact (n / 2) * fact (n - n / 2)) * (choose n k * (fact k * fact (n - k))) := by
            rw [h1]
      _ ≤ (fact (n / 2) * fact (n - n / 2)) * (choose n (n / 2) * (fact k * fact (n - k))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
      _ = (choose n (n / 2) * (fact (n / 2) * fact (n - n / 2))) * (fact k * fact (n - k)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = fact n * (fact k * fact (n - k)) := by rw [h2]
      _ = (fact k * fact (n - k)) * fact n := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul (fact_pos n)

/-- For any strict interior split 1 <= b < d, 2 * b! * (d - b)! <= d!. -/
theorem two_mul_fact_split_le {d b : Nat} (hb : 1 ≤ b) (hbd : b < d) :
    2 * (fact b * fact (d - b)) ≤ fact d := by
  have hc : 2 ≤ choose d b := by
    by_cases hhalf : b ≤ d / 2
    · have h1 := choose_mono_half hb hhalf
      rw [choose_one_right] at h1
      omega
    · have hdb1 : 1 ≤ d - b := by omega
      have hdb2 : d - b ≤ d / 2 := by omega
      have h1 := choose_mono_half hdb1 hdb2
      rw [choose_one_right, choose_symm (Nat.le_of_lt hbd)] at h1
      omega
  calc
    2 * (fact b * fact (d - b))
        ≤ choose d b * (fact b * fact (d - b)) := Nat.mul_le_mul_right _ hc
    _ = fact d := choose_mul_fact d b (Nat.le_of_lt hbd)

/-- Middle r-layer window lower bound: for r in [1, n + 1] and lo = (n + 1 - r) / 2,
    every k in [lo, lo + r) has C(n, lo) <= C(n, k). -/
theorem choose_ge_window_min {n r k : Nat} (_hr1 : 1 ≤ r) (hr2 : r ≤ n + 1)
    (hk1 : (n + 1 - r) / 2 ≤ k) (hk2 : k < (n + 1 - r) / 2 + r) :
    choose n ((n + 1 - r) / 2) ≤ choose n k := by
  by_cases hkn : k ≤ n / 2
  · exact choose_mono_half hk1 hkn
  · have hkn_le : k ≤ n := by omega
    have hsym : choose n k = choose n (n - k) := (choose_symm hkn_le).symm
    rw [hsym]
    exact choose_mono_half (by omega) (by omega)

/-- Outside the middle r-layer window [lo, lo + r), every k <= n has C(n, k) <= C(n, lo). -/
theorem choose_le_window_min_outside {n r k : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1)
    (hkn : k ≤ n) (hout : k < (n + 1 - r) / 2 ∨ (n + 1 - r) / 2 + r ≤ k) :
    choose n k ≤ choose n ((n + 1 - r) / 2) := by
  have hlo : (n + 1 - r) / 2 ≤ n / 2 := by omega
  cases hout with
  | inl hlt =>
    exact choose_mono_half (Nat.le_of_lt hlt) hlo
  | inr hge =>
    have hsym : choose n k = choose n (n - k) := (choose_symm hkn).symm
    rw [hsym]
    exact choose_mono_half (by omega) hlo

/-- Sum of a Nat-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

theorem listSum_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    listSum (a :: l) f = f a + listSum l f := rfl

theorem listSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    listSum (l₁ ++ l₂) f = listSum l₁ f + listSum l₂ f := by
  induction l₁ with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [List.cons_append, listSum_cons, ih, Nat.add_assoc]

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, listSum_cons, ih]

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    listSum (l.flatMap g) f = listSum l (fun x => listSum (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, listSum_append, listSum_cons, ih]

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons _ t ih =>
    simp only [listSum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem listSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    c * listSum l f = listSum l (fun x => c * f x) := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum_cons, Nat.mul_add, ih]

theorem listSum_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l f * c = listSum l (fun x => f x * c) := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum_cons, Nat.add_mul, ih]

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum_cons, ih]
    omega

theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_le_listSum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [listSum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listSum_indicator {α : Type} (l : List α) (p : α → Bool) :
    listSum l (fun x => if p x then 1 else 0) = l.countP p := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum_cons, List.countP_cons, ih]
    cases p a <;> simp [Nat.add_comm]

theorem listSum_filter_eq_if {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    listSum (l.filter p) f = listSum l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [List.filter_cons, listSum_cons]
    cases hpa : p a
    · simp [ih]
    · simp [listSum_cons, ih]

theorem listSum_split_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    listSum l f = listSum (l.filter p) f + listSum (l.filter (fun x => !p x)) f := by
  rw [listSum_filter_eq_if, listSum_filter_eq_if, ← listSum_add]
  apply listSum_congr
  intro x _
  cases p x <;> simp

theorem listSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum l₁ (fun a => listSum l₂ (fun b => f a b)) =
    listSum l₂ (fun b => listSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [listSum_nil]
    symm
    have : listSum l₂ (fun _ => 0) = l₂.length * 0 := listSum_const l₂ 0
    simpa using this
  | cons a t ih =>
    simp only [listSum_cons, listSum_add, ih]

/-- Cardinality (popcount) of bitmask A restricted to [n] = {0, ..., n - 1}. -/
def card (n A : Nat) : Nat :=
  (List.range n).countP (fun i => A.testBit i)

/-- Subset relation on [n]: every element i < n in A is also in B. -/
def subsetOf (n A B : Nat) : Prop :=
  ∀ i, i < n → A.testBit i = true → B.testBit i = true

/-- Decidable boolean subset check on [n]. -/
def subsetOfBool (n A B : Nat) : Bool :=
  (List.range n).all (fun i => !A.testBit i || B.testBit i)

/-- Strict subset relation on [n]. -/
def strictSub (n A B : Nat) : Prop :=
  subsetOf n A B ∧ A ≠ B

/-- Decidable boolean strict subset check on [n]. -/
def strictSubBool (n A B : Nat) : Bool :=
  subsetOfBool n A B && (A != B)

theorem subsetOfBool_eq_true (n A B : Nat) :
    subsetOfBool n A B = true ↔ subsetOf n A B := by
  unfold subsetOfBool subsetOf
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi hA
    have := h i hi
    rw [hA] at this
    simpa using this
  · intro h i hi
    cases hA : A.testBit i
    · left; rfl
    · right; exact h i hi hA

theorem strictSubBool_eq_true (n A B : Nat) :
    strictSubBool n A B = true ↔ strictSub n A B := by
  unfold strictSubBool strictSub
  simp only [Bool.and_eq_true, subsetOfBool_eq_true, bne_iff_ne]

theorem subsetOf_refl (n A : Nat) : subsetOf n A A :=
  fun _ _ h => h

theorem subsetOf_trans {n A B C : Nat} (hAB : subsetOf n A B) (hBC : subsetOf n B C) :
    subsetOf n A C :=
  fun i hi hA => hBC i hi (hAB i hi hA)

theorem lt_two_pow_testBit_false {n A i : Nat} (hA : A < 2 ^ n) (hi : n ≤ i) :
    A.testBit i = false := by
  have hlt : A < 2 ^ i := Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by omega) hi)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

theorem eq_of_testBit_eq_below {n A B : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n)
    (heq : ∀ i < n, A.testBit i = B.testBit i) : A = B := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact heq i hi
  · rw [lt_two_pow_testBit_false hA (by omega), lt_two_pow_testBit_false hB (by omega)]

theorem subsetOf_antisymm {n A B : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n)
    (hAB : subsetOf n A B) (hBA : subsetOf n B A) : A = B := by
  apply eq_of_testBit_eq_below hA hB
  intro i hi
  cases hAi : A.testBit i <;> cases hBi : B.testBit i
  · rfl
  · have := hBA i hi hBi; rw [hAi] at this; exact absurd this (by decide)
  · have := hAB i hi hAi; rw [hBi] at this; exact absurd this (by decide)
  · rfl

theorem strictSub_trans {n A B C : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n) (hC : C < 2 ^ n)
    (hAB : strictSub n A B) (hBC : strictSub n B C) : strictSub n A C := by
  refine ⟨subsetOf_trans hAB.1 hBC.1, ?_⟩
  intro hAC
  subst hAC
  exact hAB.2 (subsetOf_antisymm hA hB hAB.1 hBC.1)

theorem card_le_n (n A : Nat) : card n A ≤ n := by
  unfold card
  calc
    (List.range n).countP (fun i => A.testBit i) ≤ (List.range n).length := List.countP_le_length
    _ = n := List.length_range

theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons]
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans iht (Nat.le_add_right _ _)
    · have hqa := h a (List.mem_cons_self ..) hpa
      simp [hqa, iht]

theorem eq_of_countP_eq_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, p x = true → q x = true)
    (heq : l.countP p = l.countP q) :
    ∀ x ∈ l, p x = q x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.countP_cons] at heq
    have iht_le := countP_le_of_imp t p q (fun x hx => himp x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · cases hqa : q a
      · rw [hpa, hqa] at heq
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · rw [hpa, hqa]
        · exact ih (fun y hy => himp y (List.mem_cons_of_mem a hy)) heq x hxt
      · rw [hpa, hqa] at heq
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ↓reduceIte] at heq
        omega
    · have hqa := himp a (List.mem_cons_self ..) hpa
      rw [hpa, hqa] at heq
      simp only [↓reduceIte] at heq
      have hteq : t.countP p = t.countP q := by omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · rw [hpa, hqa]
      · exact ih (fun y hy => himp y (List.mem_cons_of_mem a hy)) hteq x hxt

theorem card_le_of_subsetOf {n A B : Nat} (hAB : subsetOf n A B) :
    card n A ≤ card n B := by
  apply countP_le_of_imp
  intro i hi hAi
  exact hAB i (List.mem_range.mp hi) hAi

theorem eq_of_subsetOf_of_card_eq {n A B : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n)
    (hAB : subsetOf n A B) (hcard : card n A = card n B) : A = B := by
  apply eq_of_testBit_eq_below hA hB
  intro i hi
  exact eq_of_countP_eq_of_imp (List.range n) (fun j => A.testBit j) (fun j => B.testBit j)
    (fun j hj => hAB j (List.mem_range.mp hj)) hcard i (List.mem_range.mpr hi)

theorem card_lt_of_strictSub {n A B : Nat} (hA : A < 2 ^ n) (hB : B < 2 ^ n)
    (hAB : strictSub n A B) : card n A < card n B := by
  have hle := card_le_of_subsetOf hAB.1
  by_cases heq : card n A = card n B
  · exact absurd (eq_of_subsetOf_of_card_eq hA hB hAB.1 heq) hAB.2
  · omega

theorem card_zero (A : Nat) : card 0 A = 0 := rfl

theorem card_succ (n A : Nat) :
    card (n + 1) A = card n A + if A.testBit n then 1 else 0 := by
  unfold card
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  cases A.testBit n <;> simp

theorem testBit_add_two_pow {n A i : Nat} (hA : A < 2 ^ n) :
    (A + 2 ^ n).testBit i = if i = n then true else A.testBit i := by
  by_cases hin : i = n
  · subst hin
    simp only [↓reduceIte]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hA]
    rfl
  · simp only [hin, ↓reduceIte]
    by_cases hlt : i < n
    · have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
        have h1 : n = i + (1 + (n - i - 1)) := by omega
        calc
          2 ^ n = 2 ^ (i + (1 + (n - i - 1))) := congrArg (2 ^ ·) h1
          _ = 2 ^ i * 2 ^ (1 + (n - i - 1)) := Nat.pow_add 2 i (1 + (n - i - 1))
          _ = 2 ^ i * (2 ^ 1 * 2 ^ (n - i - 1)) := by rw [Nat.pow_add]
          _ = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by rw [Nat.pow_one]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          hpow, Nat.add_mul_div_left _ _ hpos, Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hmod : (A / 2 ^ i + 2 * 2 ^ (n - i - 1)) % 2 = (A / 2 ^ i) % 2 := by omega
      rw [hmod]
    · have hge : n + 1 ≤ i := by omega
      have hlt1 : A + 2 ^ n < 2 ^ (n + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      rw [lt_two_pow_testBit_false hlt1 hge, lt_two_pow_testBit_false hA (by omega)]

theorem card_add_two_pow {n A : Nat} (hA : A < 2 ^ n) :
    card n (A + 2 ^ n) = card n A := by
  unfold card
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro i hi
  have hlt : i < n := List.mem_range.mp hi
  rw [testBit_add_two_pow hA]
  have hne : i ≠ n := by omega
  simp [hne]

/-- The k-th layer of the Boolean lattice B_n: all bitmasks A < 2^n of cardinality k. -/
def layer (n k : Nat) : List Nat :=
  (List.range (2 ^ n)).filter (fun A => card n A == k)

/-- Choice-free proof that List.range n has no duplicates. -/
theorem nodup_range_cf : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨nodup_range_cf n, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    have halt : a < n := List.mem_range.mp ha
    have hbeq : b = n := List.mem_singleton.mp hb
    omega

theorem layer_nodup (n k : Nat) : (layer n k).Nodup :=
  (nodup_range_cf (2 ^ n)).filter _

theorem mem_layer {n k A : Nat} :
    A ∈ layer n k ↔ A < 2 ^ n ∧ card n A = k := by
  unfold layer
  simp [List.mem_filter, List.mem_range]

theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun x => x + a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
    simp [Nat.add_comm]

/-- Choice-free replacement for List.filter_eq_nil_iff. -/
theorem filter_eq_nil_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | a :: t, h => by
    have ha : p a = false := h a (List.mem_cons_self ..)
    simp only [List.filter_cons, ha]
    exact filter_eq_nil_of_all_false (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Choice-free replacement for List.countP_eq_zero (forward). -/
theorem countP_eq_zero_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.countP p = 0
  | [], _ => rfl
  | a :: t, h => by
    have ha : p a = false := h a (List.mem_cons_self ..)
    simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countP_eq_zero_of_all_false (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Choice-free replacement for List.countP_eq_zero (backward). -/
theorem all_false_of_countP_eq_zero {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.countP p = 0 → ∀ x ∈ l, p x = false
  | [], _, _, hx => by cases hx
  | a :: t, hc, x, hx => by
    simp only [List.countP_cons] at hc
    cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hpa
      · exact all_false_of_countP_eq_zero hc x hxt
    · simp only [hpa, ↓reduceIte] at hc
      omega

/-- Choice-free removal of the first occurrence of an element using DecidableEq. -/
def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: removeFirst a xs

theorem length_removeFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∈ l → (removeFirst a l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
    unfold removeFirst
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hxa
      · have ih := length_removeFirst_of_mem a hxs
        omega

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {l : List α}, b ∈ l → b ∈ removeFirst a l
  | [], h => by cases h
  | x :: xs, h => by
    unfold removeFirst
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd hxa hne
      · exact hxs
    · simp only [hxa, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (mem_removeFirst_of_ne hne hxs)

/-- Exact cardinality of the k-th layer of B_n is C(n, k). -/
theorem layer_length : ∀ n k : Nat, (layer n k).length = choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by
    unfold layer
    simp [card, choose]
  | n + 1, k => by
    unfold layer
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow, range_add_eq, List.filter_append, List.length_append, List.filter_map, List.length_map]
    have hlow : ((List.range (2 ^ n)).filter (fun A => card (n + 1) A == k)).length =
                (layer n k).length := by
      unfold layer
      congr 1
      apply List.filter_congr
      intro A hA
      have hAlt : A < 2 ^ n := List.mem_range.mp hA
      rw [card_succ, lt_two_pow_testBit_false hAlt (Nat.le_refl n)]
      simp
    dsimp only [Function.comp_def]
    rw [hlow]
    cases k with
    | zero =>
      have hempty : (List.range (2 ^ n)).filter (fun A => card (n + 1) (A + 2 ^ n) == 0) = [] := by
        apply filter_eq_nil_of_all_false
        intro A hA
        have hAlt : A < 2 ^ n := List.mem_range.mp hA
        rw [card_succ, card_add_two_pow hAlt, testBit_add_two_pow hAlt]
        simp
      rw [hempty, List.length_nil, layer_length n 0, choose_zero_right, choose_zero_right, Nat.add_zero]
    | succ k' =>
      have hhigh : ((List.range (2 ^ n)).filter (fun A => card (n + 1) (A + 2 ^ n) == k' + 1)).length =
                   (layer n k').length := by
        unfold layer
        congr 1
        apply List.filter_congr
        intro A hA
        have hAlt : A < 2 ^ n := List.mem_range.mp hA
        rw [card_succ, card_add_two_pow hAlt, testBit_add_two_pow hAlt]
        simp
      rw [hhigh, layer_length n (k' + 1), layer_length n k', choose_succ_succ, Nat.add_comm]

/-- A Nodup list whose elements all lie in another list has length <= that list's length. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ⟨ha_not_t, ht_nd⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have ht_sub : ∀ x ∈ t, x ∈ removeFirst a l₂ := by
      intro x hx
      have hxa : x ≠ a := fun heq => ha_not_t (heq ▸ hx)
      exact mem_removeFirst_of_ne hxa (hsub x (List.mem_cons_of_mem a hx))
    have ih := length_le_of_nodup_subset ht_nd ht_sub
    have herase := length_removeFirst_of_mem a ha_in
    simp only [List.length_cons]
    omega

/-- Any Nodup family of subsets of [n] has at most C(n, k) sets of cardinality k. -/
theorem family_layer_card_le_choose {n k : Nat} {F : List Nat}
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) :
    (F.filter (fun A => card n A == k)).length ≤ choose n k := by
  rw [← layer_length n k]
  apply length_le_of_nodup_subset (hnd.filter _)
  intro A hA
  have ⟨hAF, hAk⟩ := List.mem_filter.mp hA
  exact mem_layer.mpr ⟨hbound A hAF, beq_iff_eq.mp hAk⟩

end ExtremalSetTheory
