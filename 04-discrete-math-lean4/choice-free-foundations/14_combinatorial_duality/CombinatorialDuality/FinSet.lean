-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality.FinSet
  Choice-free finite combinatorics over `Fin n` using only Lean 4 `Init`.
-/

namespace CombinatorialDuality

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv : i.val = n := congrArg Fin.val h
  omega

/-- Finite sum of a `Nat`-valued function over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_lt_of_le_of_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (j : Fin n) (hlt : f j < g j) :
    finSum n f < finSum n g := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    revert hlt
    refine Fin.lastCases ?_ ?_ j
    · intro hltLast
      exact Nat.add_lt_add_of_le_of_lt (finSum_mono (fun i => hle i.castSucc)) hltLast
    · intro i hltInit
      exact Nat.add_lt_add_of_lt_of_le
        (ih (fun k => hle k.castSucc) i hltInit) (hle (Fin.last n))

theorem finSum_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    finSum n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro h i
      simp only [finSum] at h
      have h1 : finSum n (fun k => f k.castSucc) = 0 := by omega
      have h2 : f (Fin.last n) = 0 := by omega
      refine Fin.lastCases ?_ ?_ i
      · exact h2
      · intro k; exact (ih.mp h1) k
    · intro h
      simp only [finSum, h (Fin.last n), Nat.add_zero]
      exact ih.mpr (fun k => h k.castSucc)

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.succ_mul]

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.add_mul]

theorem finSum_ite_eq {n : Nat} (j : Fin n) (v : Nat) :
    finSum n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ j
    · have hzero : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        apply finSum_eq_zero_iff.mpr
        intro i
        have hne : i.castSucc ≠ Fin.last n := castSucc_ne_last i
        simp [hne]
      simp [hzero]
    · intro k
      have hne : Fin.last n ≠ k.castSucc := (castSucc_ne_last k).symm
      have hconv : finSum n (fun i : Fin n => if i.castSucc = k.castSucc then v else 0) =
          finSum n (fun i : Fin n => if i = k then v else 0) := by
        apply finSum_congr
        intro i
        by_cases h : i = k
        · subst h; simp
        · have h' : i.castSucc ≠ k.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h']
      simp [hne, hconv, ih k]

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (v : Nat) :
    finSum n (fun i => if j = i then v else 0) = v := by
  rw [finSum_congr (g := fun i => if i = j then v else 0) (fun i => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h'])]
  exact finSum_ite_eq j v

theorem finSum_update_eq {n : Nat} (f : Fin n → Nat) (j : Fin n) (v : Nat) :
    finSum n (fun i => if i = j then v else f i) + f j = finSum n f + v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ j
    · have hconv : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then v else f i.castSucc) =
          finSum n (fun i : Fin n => f i.castSucc) := by
        apply finSum_congr
        intro i
        have hne : i.castSucc ≠ Fin.last n := castSucc_ne_last i
        simp [hne]
      simp [hconv]
      omega
    · intro k
      have hne : Fin.last n ≠ k.castSucc := (castSucc_ne_last k).symm
      have hconv : finSum n (fun i : Fin n => if i.castSucc = k.castSucc then v else f i.castSucc) =
          finSum n (fun i : Fin n => if i = k then v else f i.castSucc) := by
        apply finSum_congr
        intro i
        by_cases h : i = k
        · subst h; simp
        · have h' : i.castSucc ≠ k.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h']
      have hih := ih (fun i => f i.castSucc) k
      simp only [hne, ite_false, hconv]
      omega

theorem finSum_le_of_mem {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    f j ≤ finSum n f := by
  have h1 : finSum n (fun i => if i = j then f j else 0) ≤ finSum n f := by
    apply finSum_mono
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [finSum_ite_eq] at h1
  exact h1

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp [finSum, finSum_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_split {n : Nat} (P : Fin n → Bool) (f : Fin n → Nat) :
    finSum n f =
      finSum n (fun i => if P i then f i else 0) +
      finSum n (fun i => if !P i then f i else 0) := by
  rw [← finSum_add]
  apply finSum_congr
  intro i
  cases h : P i <;> simp

theorem finSum_sub_add {n : Nat} {f g : Fin n → Nat} (h : ∀ i, g i ≤ f i) :
    finSum n (fun i => f i - g i) + finSum n g = finSum n f := by
  rw [← finSum_add]
  apply finSum_congr
  intro i
  exact Nat.sub_add_cancel (h i)

/-- Cardinality of a decidable (`Bool`-valued) subset of `Fin n`. -/
def card {n : Nat} (S : Fin n → Bool) : Nat :=
  finSum n (fun i => if S i then 1 else 0)

theorem card_congr {n : Nat} {S T : Fin n → Bool} (h : ∀ i, S i = T i) :
    card S = card T := by
  unfold card
  exact finSum_congr (fun i => by rw [h i])

theorem card_empty (n : Nat) : card (fun _ : Fin n => false) = 0 := by
  unfold card
  simp [finSum_zero]

theorem card_univ (n : Nat) : card (fun _ : Fin n => true) = n := by
  unfold card
  simp [finSum_const]

theorem card_le_n {n : Nat} (S : Fin n → Bool) : card S ≤ n := by
  have h := finSum_mono (n := n) (f := fun i => if S i then 1 else 0) (g := fun _ => 1) (fun i => by
    cases S i <;> decide)
  rw [finSum_const, Nat.mul_one] at h
  exact h

theorem card_mono {n : Nat} {S T : Fin n → Bool}
    (h : ∀ i, S i = true → T i = true) : card S ≤ card T := by
  unfold card
  apply finSum_mono
  intro i
  cases hS : S i
  · simp
  · simp [h i hS]

theorem card_lt_of_ssubset {n : Nat} {S T : Fin n → Bool}
    (hsub : ∀ i, S i = true → T i = true)
    (j : Fin n) (hSj : S j = false) (hTj : T j = true) :
    card S < card T := by
  unfold card
  apply finSum_lt_of_le_of_lt _ j
  · simp [hSj, hTj]
  · intro i
    cases hS : S i
    · simp
    · simp [hsub i hS]

theorem card_compl {n : Nat} (S : Fin n → Bool) :
    card S + card (fun i => !S i) = n := by
  unfold card
  rw [← finSum_add]
  have h : finSum n (fun i => (if S i then 1 else 0) + (if !S i then 1 else 0)) =
      finSum n (fun _ => 1) := by
    apply finSum_congr
    intro i
    cases S i <;> decide
  rw [h, finSum_const, Nat.mul_one]

theorem card_split {n : Nat} (S P : Fin n → Bool) :
    card S = card (fun i => S i && P i) + card (fun i => S i && !P i) := by
  unfold card
  rw [← finSum_add]
  apply finSum_congr
  intro i
  cases hS : S i <;> cases hP : P i <;> simp [hS, hP]

theorem card_eq_zero_iff {n : Nat} {S : Fin n → Bool} :
    card S = 0 ↔ ∀ i, S i = false := by
  unfold card
  rw [finSum_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i
    cases hS : S i
    · rfl
    · simp [hS] at hi
  · intro h i
    simp [h i]

theorem card_eq_n_iff {n : Nat} {S : Fin n → Bool} :
    card S = n ↔ ∀ i, S i = true := by
  have hc := card_compl S
  constructor
  · intro h i
    have h0 : card (fun j => !S j) = 0 := by omega
    have hi := card_eq_zero_iff.mp h0 i
    cases hS : S i
    · simp [hS] at hi
    · rfl
  · intro h
    rw [card_congr (T := fun _ => true) h, card_univ]

theorem card_singleton {n : Nat} (j : Fin n) :
    card (fun i => decide (i = j)) = 1 := by
  unfold card
  have h : finSum n (fun i => if decide (i = j) then 1 else 0) =
      finSum n (fun i => if i = j then 1 else 0) := by
    apply finSum_congr
    intro i
    by_cases hij : i = j <;> simp [hij]
  rw [h, finSum_ite_eq]

theorem card_insert_false {n : Nat} (S : Fin n → Bool) (j : Fin n) (hSj : S j = false) :
    card (fun i => if i = j then true else S i) = card S + 1 := by
  unfold card
  have h := finSum_update_eq (fun i => if S i then 1 else 0) j 1
  simp only [hSj, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  have hconv : finSum n (fun i => if (if i = j then true else S i) = true then 1 else 0) =
      finSum n (fun i => if i = j then 1 else if S i = true then 1 else 0) := by
    apply finSum_congr
    intro i
    by_cases hij : i = j <;> simp [hij]
  rw [hconv, h]

theorem card_erase_true {n : Nat} (S : Fin n → Bool) (j : Fin n) (hSj : S j = true) :
    card (fun i => if i = j then false else S i) + 1 = card S := by
  unfold card
  have h := finSum_update_eq (fun i => if S i then 1 else 0) j 0
  simp only [hSj, ↓reduceIte, Nat.add_zero] at h
  have hconv : finSum n (fun i => if (if i = j then false else S i) = true then 1 else 0) =
      finSum n (fun i => if i = j then 0 else if S i = true then 1 else 0) := by
    apply finSum_congr
    intro i
    by_cases hij : i = j <;> simp [hij]
  rw [hconv, h]

/-- Fundamental choice-free counting lemma: if `g : Fin n → Fin m` maps `S` into `T`
    and is injective on `S`, then `card S ≤ card T`. -/
theorem card_le_of_injOn {n m : Nat} {S : Fin n → Bool} {T : Fin m → Bool}
    (g : Fin n → Fin m)
    (hmaps : ∀ i, S i = true → T (g i) = true)
    (hinj : ∀ i₁ i₂, S i₁ = true → S i₂ = true → g i₁ = g i₂ → i₁ = i₂) :
    card S ≤ card T := by
  induction n generalizing T with
  | zero =>
    simp [card, finSum]
  | succ n ih =>
    unfold card
    simp only [finSum]
    cases hLast : S (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (S := fun i => S i.castSucc) (T := T)
        (g := fun i => g i.castSucc)
        (fun i hi => hmaps i.castSucc hi)
        (fun i₁ i₂ h₁ h₂ heq => Fin.castSucc_inj.mp (hinj i₁.castSucc i₂.castSucc h₁ h₂ heq))
    · simp only [↓reduceIte]
      let T' : Fin m → Bool := fun y => if y = g (Fin.last n) then false else T y
      have hTlast : T (g (Fin.last n)) = true := hmaps (Fin.last n) hLast
      have hErase : card T' + 1 = card T := card_erase_true T (g (Fin.last n)) hTlast
      have hSub : card (fun i : Fin n => S i.castSucc) ≤ card T' := by
        apply ih (S := fun i => S i.castSucc) (T := T') (g := fun i => g i.castSucc)
        · intro i hi
          have hne : g i.castSucc ≠ g (Fin.last n) := by
            intro heq
            have heq' := hinj i.castSucc (Fin.last n) hi hLast heq
            exact castSucc_ne_last i heq'
          simp [T', hne, hmaps i.castSucc hi]
        · intro i₁ i₂ h₁ h₂ heq
          exact Fin.castSucc_inj.mp (hinj i₁.castSucc i₂.castSucc h₁ h₂ heq)
      unfold card at hSub hErase
      dsimp only at hSub hErase
      omega

/-- Pigeonhole principle: no injection from `Fin (n + 1)` into `Fin n`. -/
theorem no_inj_succ {n : Nat} (g : Fin (n + 1) → Fin n)
    (hinj : ∀ i₁ i₂, g i₁ = g i₂ → i₁ = i₂) : False := by
  have h := card_le_of_injOn (S := fun _ : Fin (n + 1) => true) (T := fun _ : Fin n => true) g
    (fun _ _ => rfl) (fun i₁ i₂ _ _ heq => hinj i₁ i₂ heq)
  rw [card_univ, card_univ] at h
  omega

/-- Constructive search for an index in `Fin n` satisfying a `Bool` predicate. -/
def finExists : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, P =>
    match finExists n (fun i => P i.castSucc) with
    | some i => some i.castSucc
    | none => if P (Fin.last n) then some (Fin.last n) else none

theorem finExists_some {n : Nat} {P : Fin n → Bool} {i : Fin n}
    (h : finExists n P = some i) : P i = true := by
  induction n with
  | zero => simp [finExists] at h
  | succ n ih =>
    unfold finExists at h
    cases hrec : finExists n (fun k => P k.castSucc) with
    | some k =>
      simp [hrec] at h
      subst h
      exact ih hrec
    | none =>
      simp [hrec] at h
      cases hlast : P (Fin.last n) with
      | true =>
        simp [hlast] at h
        subst h
        exact hlast
      | false =>
        simp [hlast] at h

theorem finExists_none {n : Nat} {P : Fin n → Bool}
    (h : finExists n P = none) : ∀ i, P i = false := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    unfold finExists at h
    cases hrec : finExists n (fun k => P k.castSucc) with
    | some k => simp [hrec] at h
    | none =>
      simp [hrec] at h
      cases hlast : P (Fin.last n) with
      | true => simp [hlast] at h
      | false =>
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro k; exact ih hrec k

theorem finExists_isSome_iff {n : Nat} {P : Fin n → Bool} :
    (finExists n P).isSome = true ↔ ∃ i, P i = true := by
  constructor
  · intro h
    cases heq : finExists n P with
    | none => simp [heq] at h
    | some i => exact ⟨i, finExists_some heq⟩
  · rintro ⟨i, hi⟩
    cases heq : finExists n P with
    | some _ => rfl
    | none =>
      have hfalse := finExists_none heq i
      rw [hfalse] at hi
      contradiction

theorem finExists_of_card_pos {n : Nat} {S : Fin n → Bool} (h : 0 < card S) :
    ∃ i, S i = true := by
  cases heq : finExists n S with
  | some i => exact ⟨i, finExists_some heq⟩
  | none =>
    have hall := finExists_none heq
    have h0 := card_eq_zero_iff.mpr hall
    omega

/-- Constructive minimum of `f : Fin (n + 1) → Nat`, returning the minimizing index. -/
def finArgmin : (n : Nat) → (Fin (n + 1) → Nat) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, f =>
    let best := (finArgmin n (fun i => f i.castSucc)).castSucc
    if f (Fin.last (n + 1)) < f best then Fin.last (n + 1) else best

theorem finArgmin_le {n : Nat} (f : Fin (n + 1) → Nat) (i : Fin (n + 1)) :
    f (finArgmin n f) ≤ f i := by
  induction n with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi
    exact Nat.le_refl _
  | succ n ih =>
    unfold finArgmin
    dsimp only
    let best := (finArgmin n (fun k => f k.castSucc)).castSucc
    have hbest : ∀ k : Fin (n + 1), f best ≤ f k.castSucc := fun k =>
      ih (fun j => f j.castSucc) k
    by_cases hlt : f (Fin.last (n + 1)) < f best
    · change f (if f (Fin.last (n + 1)) < f best then Fin.last (n + 1) else best) ≤ f i
      simp only [hlt, ↓reduceIte]
      refine Fin.lastCases ?_ ?_ i
      · exact Nat.le_refl _
      · intro k; exact Nat.le_trans (Nat.le_of_lt hlt) (hbest k)
    · change f (if f (Fin.last (n + 1)) < f best then Fin.last (n + 1) else best) ≤ f i
      simp only [hlt, ↓reduceIte]
      refine Fin.lastCases ?_ ?_ i
      · omega
      · intro k; exact hbest k

/-- Constructive rank of `r` among elements of `S : Fin n → Bool` (maps `S` bijectively to `0 .. card S - 1`). -/
def rankInSet {n : Nat} (S : Fin n → Bool) (r : Fin n) : Nat :=
  finSum n (fun i => if i.val < r.val && S i then 1 else 0)

theorem rankInSet_lt_card {n : Nat} (S : Fin n → Bool) (r : Fin n) (hr : S r = true) :
    rankInSet S r < card S := by
  unfold rankInSet card
  apply finSum_lt_of_le_of_lt _ r
  · simp [hr]
  · intro i
    cases hSi : S i
    · simp
    · by_cases hlt : i.val < r.val <;> simp [hlt]

theorem rankInSet_inj {n : Nat} (S : Fin n → Bool) {r₁ r₂ : Fin n}
    (h₁ : S r₁ = true) (h₂ : S r₂ = true) (heq : rankInSet S r₁ = rankInSet S r₂) :
    r₁ = r₂ := by
  by_cases hlt : r₁.val < r₂.val
  · have hstrict : rankInSet S r₁ < rankInSet S r₂ := by
      unfold rankInSet
      apply finSum_lt_of_le_of_lt _ r₁
      · simp [hlt, h₁]
      · intro i
        by_cases hi1 : i.val < r₁.val
        · have hi2 : i.val < r₂.val := Nat.lt_trans hi1 hlt
          cases S i <;> simp [hi1, hi2]
        · simp [hi1]
    omega
  · by_cases hgt : r₂.val < r₁.val
    · have hstrict : rankInSet S r₂ < rankInSet S r₁ := by
        unfold rankInSet
        apply finSum_lt_of_le_of_lt _ r₂
        · simp [hgt, h₂]
        · intro i
          by_cases hi2 : i.val < r₂.val
          · have hi1 : i.val < r₁.val := Nat.lt_trans hi2 hgt
            cases S i <;> simp [hi1, hi2]
          · simp [hi2]
      omega
    · exact Fin.ext (by omega)

/-- A permutation of `Fin n` with an explicit inverse. -/
structure Perm (n : Nat) where
  fn : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ i, inv (fn i) = i
  right_inv : ∀ j, fn (inv j) = j

/-- Construct a `Perm n` from any injective function `f : Fin n → Fin n` (zero Choice!). -/
def permOfInj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) : Perm n :=
  have hsurj : ∀ j : Fin n, ∃ i : Fin n, f i = j := by
    intro j
    let T : Fin n → Bool := fun y => (finExists n (fun i => decide (f i = y))).isSome
    have hmaps : ∀ i : Fin n, T (f i) = true := by
      intro i
      exact finExists_isSome_iff.mpr ⟨i, by simp⟩
    have hcard : n ≤ card T := by
      have h := card_le_of_injOn (S := fun _ => true) (T := T) f
        (fun i _ => hmaps i) (fun i₁ i₂ _ _ heq => hinj i₁ i₂ heq)
      rw [card_univ] at h
      exact h
    have hcardEq : card T = n := Nat.le_antisymm (card_le_n T) hcard
    have hTj : T j = true := card_eq_n_iff.mp hcardEq j
    rcases finExists_isSome_iff.mp hTj with ⟨i, hi⟩
    exact ⟨i, of_decide_eq_true hi⟩
  let invFn : Fin n → Fin n := fun j =>
    match h : finExists n (fun i => decide (f i = j)) with
    | some i => i
    | none =>
      have hfalse : False := by
        rcases hsurj j with ⟨i, hi⟩
        have h0 := finExists_none h i
        simp [hi] at h0
      False.elim hfalse
  { fn := f
    inv := invFn
    left_inv := fun i => by
      dsimp only [invFn]
      split
      · next i' heq =>
        have hf : f i' = f i := of_decide_eq_true (finExists_some heq)
        exact hinj i' i hf
      · next heq =>
        have h0 := finExists_none heq i
        simp at h0
    right_inv := fun j => by
      dsimp only [invFn]
      split
      · next i' heq =>
        exact of_decide_eq_true (finExists_some heq)
      · next heq =>
        rcases hsurj j with ⟨i, hi⟩
        have h0 := finExists_none heq i
        simp [hi] at h0 }

/-- Reindexing a `finSum` by a permutation preserves the sum. -/
theorem finSum_perm {n : Nat} (π : Perm n) (f : Fin n → Nat) :
    finSum n (fun i => f (π.fn i)) = finSum n f := by
  have haux : ∀ (k : Nat) (S : Fin n → Bool),
      card S = k →
      finSum n (fun i => if S (π.fn i) then f (π.fn i) else 0) =
      finSum n (fun j => if S j then f j else 0) := by
    intro k
    induction k with
    | zero =>
      intro S hk
      have hS := card_eq_zero_iff.mp hk
      have hL : finSum n (fun i => if S (π.fn i) then f (π.fn i) else 0) = 0 :=
        finSum_eq_zero_iff.mpr (fun i => by simp [hS (π.fn i)])
      have hR : finSum n (fun j => if S j then f j else 0) = 0 :=
        finSum_eq_zero_iff.mpr (fun j => by simp [hS j])
      rw [hL, hR]
    | succ k ih =>
      intro S hk
      have hpos : 0 < card S := by omega
      rcases finExists_of_card_pos hpos with ⟨j₀, hj₀⟩
      let S' : Fin n → Bool := fun j => if j = j₀ then false else S j
      have hcard' : card S' = k := by
        have he : card S' + 1 = card S := card_erase_true S j₀ hj₀
        omega
      have hih := ih S' hcard'
      have hL : finSum n (fun i => if S (π.fn i) then f (π.fn i) else 0) =
          finSum n (fun i => if S' (π.fn i) then f (π.fn i) else 0) + f j₀ := by
        have hu := finSum_update_eq
          (fun i => if S (π.fn i) then f (π.fn i) else 0) (π.inv j₀) 0
        simp only [π.right_inv, hj₀, ↓reduceIte, Nat.add_zero] at hu
        have hconv : finSum n (fun i => if i = π.inv j₀ then 0 else if S (π.fn i) = true then f (π.fn i) else 0) =
            finSum n (fun i => if S' (π.fn i) = true then f (π.fn i) else 0) := by
          apply finSum_congr
          intro i
          by_cases h : i = π.inv j₀
          · subst h; simp [S', π.right_inv]
          · have hne : π.fn i ≠ j₀ := by
              intro heq
              apply h
              have := congrArg π.inv heq
              rw [π.left_inv] at this
              exact this
            simp [S', h, hne]
        rw [hconv] at hu
        omega
      have hR : finSum n (fun j => if S j then f j else 0) =
          finSum n (fun j => if S' j then f j else 0) + f j₀ := by
        have hu := finSum_update_eq (fun j => if S j then f j else 0) j₀ 0
        simp only [hj₀, ↓reduceIte, Nat.add_zero] at hu
        have hconv : finSum n (fun j => if j = j₀ then 0 else if S j = true then f j else 0) =
            finSum n (fun j => if S' j = true then f j else 0) := by
          apply finSum_congr
          intro j
          by_cases h : j = j₀ <;> simp [S', h]
        rw [hconv] at hu
        omega
      rw [hL, hR, hih]
  have h := haux n (fun _ => true) (card_univ n)
  simpa using h

end CombinatorialDuality
