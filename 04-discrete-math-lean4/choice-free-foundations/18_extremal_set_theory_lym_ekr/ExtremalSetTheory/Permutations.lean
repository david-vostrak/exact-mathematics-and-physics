-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ExtremalSetTheory/Permutations.lean
  Choice-free Init-only permutation enumeration and double-counting engines:
  - Constructive enumeration of all n! permutations of a list
  - Master prefix-split factorization theorem (1-set, 2-flag, 3-flag chain counts)
  - Master position-mask permutation counting theorem (for Katona cyclic arcs)
  - Maximal chain comparability theorem on B_n
-/

import ExtremalSetTheory.BitSet

namespace ExtremalSetTheory

/-- Constructive enumeration of all permutations of a list of length m. -/
def permsAux {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | m + 1, l =>
    (List.range l.length).flatMap fun i =>
      match l[i]? with
      | none => []
      | some x => (permsAux m (l.eraseIdx i)).map (x :: ·)

/-- All permutations of a list l. -/
def perms {α : Type} (l : List α) : List (List α) :=
  permsAux l.length l

theorem countP_eraseIdx {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      (l.eraseIdx i).countP p + (if p l[i] then 1 else 0) = l.countP p
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _ => by
    simp [List.eraseIdx_zero, List.countP_cons]
  | a :: t, i + 1, hi => by
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    have ih := countP_eraseIdx p t i hi'
    simp only [List.eraseIdx_cons_succ, List.countP_cons, List.getElem_cons_succ]
    omega

theorem filter_eraseIdx_of_false {α : Type} (q : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      q l[i] = false → (l.eraseIdx i).filter q = l.filter q
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _, hq => by
    simp only [List.eraseIdx_zero, List.filter_cons, List.getElem_cons_zero] at hq ⊢
    simp [hq]
  | a :: t, i + 1, hi, hq => by
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    have hq' : q t[i] = false := by simpa using hq
    simp only [List.eraseIdx_cons_succ, List.filter_cons]
    rw [filter_eraseIdx_of_false q t i hi' hq']

theorem mem_eraseIdx_imp {α : Type} :
    ∀ {l : List α} {i : Nat} {x : α}, x ∈ l.eraseIdx i → x ∈ l
  | [], _, _, hx => by simp at hx
  | a :: t, 0, x, hx => List.mem_cons_of_mem a hx
  | a :: t, i + 1, x, hx => by
    simp only [List.eraseIdx_cons_succ, List.mem_cons] at hx ⊢
    rcases hx with rfl | hxt
    · left; rfl
    · right; exact mem_eraseIdx_imp hxt

theorem mem_of_mem_eraseIdx_or_getElem {α : Type} :
    ∀ {l : List α} {i : Nat} (hi : i < l.length) {x : α},
      x ∈ l ↔ x = l[i] ∨ x ∈ l.eraseIdx i
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _, x => by
    simp [List.eraseIdx_zero]
  | a :: t, i + 1, hi, x => by
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    have ih := @mem_of_mem_eraseIdx_or_getElem α t i hi' x
    simp only [List.eraseIdx_cons_succ, List.mem_cons, List.getElem_cons_succ]
    constructor
    · rintro (rfl | hxt)
      · right; left; rfl
      · rcases ih.mp hxt with rfl | hxe
        · left; rfl
        · right; right; exact hxe
    · rintro (rfl | rfl | hxe)
      · right; exact ih.mpr (Or.inl rfl)
      · left; rfl
      · right; exact ih.mpr (Or.inr hxe)

theorem nodup_eraseIdx {α : Type} :
    ∀ {l : List α} {i : Nat}, l.Nodup → (l.eraseIdx i).Nodup
  | [], _, h => h
  | _ :: _, 0, h => (List.nodup_cons.mp h).2
  | a :: t, i + 1, h => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp h
    simp only [List.eraseIdx_cons_succ, List.nodup_cons]
    exact ⟨fun hm => ha (mem_eraseIdx_imp hm), nodup_eraseIdx ht⟩

theorem not_mem_eraseIdx_of_nodup {α : Type} :
    ∀ {l : List α} {i : Nat} (hi : i < l.length), l.Nodup → l[i] ∉ l.eraseIdx i
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _, h => (List.nodup_cons.mp h).1
  | a :: t, i + 1, hi, h => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp h
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons]
    rintro (heq | hmem)
    · exact ha (heq ▸ List.getElem_mem hi')
    · exact not_mem_eraseIdx_of_nodup hi' ht hmem

theorem listSum_range_getElem_const {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    listSum (List.range l.length)
      (fun i => match l[i]? with | none => 0 | some x => if p x then c else 0)
      = l.countP p * c := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    have hrange : List.range (t.length + 1) = 0 :: (List.range t.length).map (· + 1) :=
      List.range_succ_eq_map
    rw [List.length_cons, hrange, listSum_cons, listSum_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.countP_cons]
    rw [ih]
    cases p a <;> simp [Nat.add_mul, Nat.add_comm]

theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = listSum l (fun x => (f x).countP p) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.countP_append, listSum_cons, ih]

theorem permsAux_length {α : Type} :
    ∀ (m : Nat) (l : List α), l.length = m → (permsAux m l).length = fact m
  | 0, _, _ => rfl
  | m + 1, l, hl => by
    simp only [permsAux, List.length_flatMap]
    have hsum : (List.map (fun i =>
        (match l[i]? with
        | none => []
        | some x => (permsAux m (l.eraseIdx i)).map (x :: ·)).length) (List.range l.length)).sum
        = listSum (List.range l.length) (fun _ => fact m) := by
      have hgen : ∀ (xs : List Nat), (∀ i ∈ xs, i < l.length) →
          (xs.map (fun i =>
            (match l[i]? with
            | none => []
            | some x => (permsAux m (l.eraseIdx i)).map (x :: ·)).length)).sum
            = listSum xs (fun _ => fact m) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons i t ih =>
          have hi : i < l.length := hxs i (List.mem_cons_self ..)
          have hget : l[i]? = some l[i] := List.getElem?_eq_getElem hi
          have hel : (l.eraseIdx i).length = m := by
            rw [List.length_eraseIdx_of_lt hi, hl]
            omega
          simp only [List.map_cons, List.sum_cons, listSum_cons, hget, List.length_map,
              permsAux_length m (l.eraseIdx i) hel, ih (fun j hj => hxs j (List.mem_cons_of_mem i hj))]
      exact hgen (List.range l.length) (fun i hi => List.mem_range.mp hi)
    rw [hsum, listSum_const, List.length_range, hl, fact_succ]

theorem perms_length {α : Type} (l : List α) : (perms l).length = fact l.length :=
  permsAux_length l.length l rfl

theorem permsAux_mem_length {α : Type} :
    ∀ (m : Nat) (l : List α), l.length = m → ∀ π ∈ permsAux m l, π.length = m
  | 0, _, _, π, hπ => by
    simp only [permsAux, List.mem_singleton] at hπ
    subst hπ; rfl
  | m + 1, l, hl, π, hπ => by
    simp only [permsAux, List.mem_flatMap, List.mem_range] at hπ
    rcases hπ with ⟨i, hi, hmem⟩
    rw [List.getElem?_eq_getElem hi] at hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨π', hπ', rfl⟩
    have hel : (l.eraseIdx i).length = m := by rw [List.length_eraseIdx_of_lt hi, hl]; omega
    simp [permsAux_mem_length m (l.eraseIdx i) hel π' hπ']

theorem permsAux_mem_countP {α : Type} (p : α → Bool) :
    ∀ (m : Nat) (l : List α), l.length = m → ∀ π ∈ permsAux m l, π.countP p = l.countP p
  | 0, l, hl, π, hπ => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    simp only [permsAux, List.mem_singleton] at hπ
    subst hπ; rfl
  | m + 1, l, hl, π, hπ => by
    simp only [permsAux, List.mem_flatMap, List.mem_range] at hπ
    rcases hπ with ⟨i, hi, hmem⟩
    rw [List.getElem?_eq_getElem hi] at hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨π', hπ', rfl⟩
    have hel : (l.eraseIdx i).length = m := by rw [List.length_eraseIdx_of_lt hi, hl]; omega
    have ih := permsAux_mem_countP p m (l.eraseIdx i) hel π' hπ'
    rw [List.countP_cons, ih, countP_eraseIdx p l i hi]

theorem permsAux_mem_iff {α : Type} :
    ∀ (m : Nat) (l : List α), l.length = m → ∀ π ∈ permsAux m l, ∀ x, x ∈ π ↔ x ∈ l
  | 0, l, hl, π, hπ, x => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    simp only [permsAux, List.mem_singleton] at hπ
    subst hπ; exact Iff.rfl
  | m + 1, l, hl, π, hπ, x => by
    simp only [permsAux, List.mem_flatMap, List.mem_range] at hπ
    rcases hπ with ⟨i, hi, hmem⟩
    rw [List.getElem?_eq_getElem hi] at hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨π', hπ', rfl⟩
    have hel : (l.eraseIdx i).length = m := by rw [List.length_eraseIdx_of_lt hi, hl]; omega
    have ih := permsAux_mem_iff m (l.eraseIdx i) hel π' hπ' x
    rw [List.mem_cons, ih, ← mem_of_mem_eraseIdx_or_getElem hi]

theorem permsAux_mem_nodup {α : Type} :
    ∀ (m : Nat) (l : List α), l.length = m → l.Nodup → ∀ π ∈ permsAux m l, π.Nodup
  | 0, _, _, _, π, hπ => by
    simp only [permsAux, List.mem_singleton] at hπ
    subst hπ; exact List.nodup_nil
  | m + 1, l, hl, hnd, π, hπ => by
    simp only [permsAux, List.mem_flatMap, List.mem_range] at hπ
    rcases hπ with ⟨i, hi, hmem⟩
    rw [List.getElem?_eq_getElem hi] at hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨π', hπ', rfl⟩
    have hel : (l.eraseIdx i).length = m := by rw [List.length_eraseIdx_of_lt hi, hl]; omega
    have hnd' := permsAux_mem_nodup m (l.eraseIdx i) hel (nodup_eraseIdx hnd) π' hπ'
    rw [List.nodup_cons]
    refine ⟨fun hmem' => ?_, hnd'⟩
    have hmem_e := (permsAux_mem_iff m (l.eraseIdx i) hel π' hπ' l[i]).mp hmem'
    exact not_mem_eraseIdx_of_nodup hi hnd hmem_e

theorem perms_range_length (n : Nat) : (perms (List.range n)).length = fact n := by
  rw [perms_length, List.length_range]

theorem mem_perms_range_length {n : Nat} {π : List Nat} (hπ : π ∈ perms (List.range n)) :
    π.length = n := by
  have := permsAux_mem_length (List.range n).length (List.range n) rfl π hπ
  rwa [List.length_range] at this

theorem mem_perms_range_nodup {n : Nat} {π : List Nat} (hπ : π ∈ perms (List.range n)) :
    π.Nodup :=
  permsAux_mem_nodup (List.range n).length (List.range n) rfl (nodup_range_cf n) π hπ

theorem mem_perms_range_iff {n : Nat} {π : List Nat} (hπ : π ∈ perms (List.range n)) (x : Nat) :
    x ∈ π ↔ x < n := by
  rw [permsAux_mem_iff (List.range n).length (List.range n) rfl π hπ x, List.mem_range]

theorem mem_perms_range_countP {n : Nat} {π : List Nat} (hπ : π ∈ perms (List.range n))
    (p : Nat → Bool) : π.countP p = (List.range n).countP p :=
  permsAux_mem_countP p (List.range n).length (List.range n) rfl π hπ

/-- Master Prefix-Split Factorization Theorem:
    The number of permutations of l whose first (l.countP p) elements satisfy p
    and whose suffix satisfies Q equals (l.countP p)! times the number of
    permutations of l.filter (!p ·) satisfying Q. -/
theorem count_permsAux_split_prefix {α : Type} (p : α → Bool) (Q : List α → Bool) :
    ∀ (m : Nat) (l : List α), l.length = m →
      (permsAux m l).countP (fun π => (π.take (l.countP p)).all p && Q (π.drop (l.countP p)))
        = fact (l.countP p) * (perms (l.filter (fun x => !p x))).countP Q
  | 0, l, hl => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    simp [permsAux, perms, fact]
  | m + 1, l, hl => by
    cases hk : l.countP p with
    | zero =>
      have hall_false : ∀ x ∈ l, p x = false := by
        intro x hx
        by_cases hpx : p x = true
        · have hpos : 0 < l.countP p := List.countP_pos_iff.mpr ⟨x, hx, hpx⟩
          omega
        · cases h : p x <;> simp_all
      have hfilt : l.filter (fun x => !p x) = l := by
        rw [List.filter_eq_self]
        intro x hx
        simp [hall_false x hx]
      rw [hfilt, fact_zero, Nat.one_mul]
      simp only [List.take_zero, List.all_nil, Bool.true_and, List.drop_zero, perms, hl]
    | succ k' =>
      simp only [permsAux, countP_flatMap]
      have hcongr : listSum (List.range l.length) (fun i =>
          (match l[i]? with
          | none => []
          | some x => (permsAux m (l.eraseIdx i)).map (x :: ·)).countP
            (fun (π : List α) => (π.take (k' + 1)).all p && Q (π.drop (k' + 1))))
          = listSum (List.range l.length) (fun i =>
            match l[i]? with
            | none => 0
            | some x => if p x then fact k' * (perms (l.filter (fun y => !p y))).countP Q else 0) := by
        apply listSum_congr
        intro i hi
        have hilt : i < l.length := List.mem_range.mp hi
        rw [List.getElem?_eq_getElem hilt]
        simp only [List.countP_map]
        cases hpx : p l[i]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply countP_eq_zero_of_all_false
          intro π' _
          simp [hpx]
        · simp only [↓reduceIte]
          have hel : (l.eraseIdx i).length = m := by rw [List.length_eraseIdx_of_lt hilt, hl]; omega
          have hck : (l.eraseIdx i).countP p = k' := by
            have hce := countP_eraseIdx p l i hilt
            rw [hpx, hk] at hce
            simp at hce
            omega
          have hfe : (l.eraseIdx i).filter (fun y => !p y) = l.filter (fun y => !p y) := by
            apply filter_eraseIdx_of_false _ l i hilt
            simp [hpx]
          have ih := count_permsAux_split_prefix p Q m (l.eraseIdx i) hel
          rw [hck, hfe] at ih
          have hfn : ((fun (π : List α) => (π.take (k' + 1)).all p && Q (π.drop (k' + 1))) ∘ (l[i] :: ·))
              = (fun π' => (π'.take k').all p && Q (π'.drop k')) := by
            funext π'
            simp [hpx]
          rw [hfn, ih]
      rw [hcongr, listSum_range_getElem_const, hk, fact_succ, Nat.mul_assoc]

theorem count_perms_split_prefix {α : Type} (l : List α) (p : α → Bool) (Q : List α → Bool) :
    (perms l).countP (fun π => (π.take (l.countP p)).all p && Q (π.drop (l.countP p)))
      = fact (l.countP p) * (perms (l.filter (fun x => !p x))).countP Q :=
  count_permsAux_split_prefix p Q l.length l rfl

/-- Whether bitmask A lies on the maximal chain determined by permutation pi of [n]. -/
def onChain (n A : Nat) (π : List Nat) : Bool :=
  (π.take (card n A)).all (fun i => A.testBit i)

/-- Every subset A of [n] lies on exactly |A|! * (n - |A|)! maximal chains. -/
theorem count_perms_onChain (n A : Nat) :
    (perms (List.range n)).countP (onChain n A) = fact (card n A) * fact (n - card n A) := by
  have h := count_perms_split_prefix (List.range n) (fun i => A.testBit i) (fun _ => true)
  simp only [Bool.and_true, List.countP_true, perms_length] at h
  have hlen : ((List.range n).filter (fun i => !A.testBit i)).length = n - card n A := by
    have hsplit : (List.range n).countP (fun i => A.testBit i) +
                  (List.range n).countP (fun i => !A.testBit i) = (List.range n).length := by
      clear h
      induction (List.range n) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.countP_cons, List.length_cons]
        cases A.testBit a <;> simp <;> omega
    rw [List.length_range] at hsplit
    rw [← List.countP_eq_length_filter]
    unfold card
    omega
  rw [hlen] at h
  exact h

theorem take_add_eq {α : Type} (l : List α) (a b : Nat) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [ih]

theorem countP_filter_subset {n A D : Nat} (hAD : subsetOf n A D) :
    ((List.range n).filter (fun i => !A.testBit i)).countP (fun i => D.testBit i)
      = card n D - card n A := by
  have hsplit : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) →
      xs.countP (fun i => D.testBit i) =
      xs.countP (fun i => A.testBit i) + (xs.filter (fun i => !A.testBit i)).countP (fun i => D.testBit i) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a t ih =>
      have ha : a < n := hxs a (List.mem_cons_self ..)
      have iht := ih (fun x hx => hxs x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons, List.filter_cons]
      cases hAa : A.testBit a
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.countP_cons]
        cases D.testBit a <;> simp <;> omega
      · have hDa := hAD a ha hAa
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDa]
        omega
  have hs := hsplit (List.range n) (fun i hi => List.mem_range.mp hi)
  unfold card
  omega

theorem length_filter_not_subset {n A D : Nat} (hAD : subsetOf n A D) :
    (((List.range n).filter (fun i => !A.testBit i)).filter (fun i => !D.testBit i)).length
      = n - card n D := by
  have heq : ((List.range n).filter (fun i => !A.testBit i)).filter (fun i => !D.testBit i) =
             (List.range n).filter (fun i => !D.testBit i) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro i hi
    have hilt : i < n := List.mem_range.mp hi
    cases hDi : D.testBit i
    · cases hAi : A.testBit i
      · rfl
      · have := hAD i hilt hAi; rw [hDi] at this; exact absurd this (by decide)
    · simp
  rw [heq, ← List.countP_eq_length_filter]
  have hsplit : (List.range n).countP (fun i => D.testBit i) +
                (List.range n).countP (fun i => !D.testBit i) = n := by
    have hs : ∀ (xs : List Nat),
        xs.countP (fun i => D.testBit i) + xs.countP (fun i => !D.testBit i) = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a t ih =>
        simp only [List.countP_cons, List.length_cons]
        cases D.testBit a <;> simp <;> omega
    simpa [List.length_range] using hs (List.range n)
  unfold card
  omega

/-- Exact 2-flag chain count: for A subseteq D, the number of maximal chains passing
    through both A and D is |A|! * (|D| - |A|)! * (n - |D|)!. -/
theorem count_perms_flag2 {n A D : Nat} (hAD : subsetOf n A D) :
    (perms (List.range n)).countP (fun π => onChain n A π && onChain n D π)
      = fact (card n A) * fact (card n D - card n A) * fact (n - card n D) := by
  have hcard : card n A ≤ card n D := card_le_of_subsetOf hAD
  have hsum : card n A + (card n D - card n A) = card n D := by omega
  have hcongr : (perms (List.range n)).countP (fun π => onChain n A π && onChain n D π) =
      (perms (List.range n)).countP (fun π =>
        (π.take (card n A)).all (fun i => A.testBit i) &&
        ((π.drop (card n A)).take (card n D - card n A)).all (fun i => D.testBit i)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro π hπ
    unfold onChain
    cases hA : (π.take (card n A)).all (fun i => A.testBit i)
    · simp
    · simp only [Bool.true_and]
      have htake : π.take (card n D) = π.take (card n A) ++ (π.drop (card n A)).take (card n D - card n A) := by
        have ht := take_add_eq π (card n A) (card n D - card n A)
        rwa [hsum] at ht
      rw [htake, List.all_append]
      have hAD_take : (π.take (card n A)).all (fun i => D.testBit i) = true := by
        rw [List.all_eq_true] at hA ⊢
        intro x hx
        have hxπ : x ∈ π := List.mem_of_mem_take hx
        have hlt : x < n := (mem_perms_range_iff hπ x).mp hxπ
        exact hAD x hlt (hA x hx)
      rw [hAD_take, Bool.true_and]
  rw [hcongr]
  have h1 := count_perms_split_prefix (List.range n) (fun i => A.testBit i)
    (fun rest => (rest.take (card n D - card n A)).all (fun i => D.testBit i))
  change (perms (List.range n)).countP (fun π =>
      (π.take (card n A)).all (fun i => A.testBit i) &&
      ((π.drop (card n A)).take (card n D - card n A)).all (fun i => D.testBit i)) = _ at h1
  rw [h1]
  let l₁ := (List.range n).filter (fun i => !A.testBit i)
  have hc1 : l₁.countP (fun i => D.testBit i) = card n D - card n A := countP_filter_subset hAD
  have h2 := count_perms_split_prefix l₁ (fun i => D.testBit i) (fun _ => true)
  simp only [Bool.and_true, List.countP_true, perms_length] at h2
  rw [hc1] at h2
  rw [h2, length_filter_not_subset hAD, Nat.mul_assoc]
  rfl

/-- Exact 3-flag chain count: for A subseteq B subseteq D, the number of maximal chains
    passing through A, B, and D is |A|! * (|B| - |A|)! * (|D| - |B|)! * (n - |D|)!. -/
theorem count_perms_flag3 {n A B D : Nat} (hAB : subsetOf n A B) (hBD : subsetOf n B D) :
    (perms (List.range n)).countP (fun π => onChain n A π && onChain n B π && onChain n D π)
      = fact (card n A) * fact (card n B - card n A) * fact (card n D - card n B) * fact (n - card n D) := by
  have hAD : subsetOf n A D := subsetOf_trans hAB hBD
  have hcAB : card n A ≤ card n B := card_le_of_subsetOf hAB
  have hcBD : card n B ≤ card n D := card_le_of_subsetOf hBD
  have hsum1 : card n A + (card n B - card n A) = card n B := by omega
  have hsum2 : card n B + (card n D - card n B) = card n D := by omega
  have hcongr : (perms (List.range n)).countP (fun π => onChain n A π && onChain n B π && onChain n D π) =
      (perms (List.range n)).countP (fun π =>
        (π.take (card n A)).all (fun i => A.testBit i) &&
        (((π.drop (card n A)).take (card n B - card n A)).all (fun i => B.testBit i) &&
         (((π.drop (card n A)).drop (card n B - card n A)).take (card n D - card n B)).all (fun i => D.testBit i))) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro π hπ
    unfold onChain
    cases hA : (π.take (card n A)).all (fun i => A.testBit i)
    · simp
    · simp only [Bool.true_and]
      have hAB_take : (π.take (card n A)).all (fun i => B.testBit i) = true := by
        rw [List.all_eq_true] at hA ⊢
        intro x hx
        exact hAB x ((mem_perms_range_iff hπ x).mp (List.mem_of_mem_take hx)) (hA x hx)
      have hB_eq : (π.take (card n B)).all (fun i => B.testBit i) =
          ((π.drop (card n A)).take (card n B - card n A)).all (fun i => B.testBit i) := by
        have ht := take_add_eq π (card n A) (card n B - card n A)
        rw [hsum1] at ht
        rw [ht, List.all_append, hAB_take, Bool.true_and]
      rw [hB_eq]
      cases hB : ((π.drop (card n A)).take (card n B - card n A)).all (fun i => B.testBit i)
      · simp
      · simp only [Bool.true_and]
        have hBfull : (π.take (card n B)).all (fun i => B.testBit i) = true := by
          rw [hB_eq, hB]
        have hBD_take : (π.take (card n B)).all (fun i => D.testBit i) = true := by
          rw [List.all_eq_true] at hBfull ⊢
          intro x hx
          exact hBD x ((mem_perms_range_iff hπ x).mp (List.mem_of_mem_take hx)) (hBfull x hx)
        have ht2 := take_add_eq π (card n B) (card n D - card n B)
        rw [hsum2] at ht2
        rw [ht2, List.all_append, hBD_take, Bool.true_and, List.drop_drop, hsum1]
  rw [hcongr]
  have h1 := count_perms_split_prefix (List.range n) (fun i => A.testBit i)
    (fun r1 => (r1.take (card n B - card n A)).all (fun i => B.testBit i) &&
               ((r1.drop (card n B - card n A)).take (card n D - card n B)).all (fun i => D.testBit i))
  change (perms (List.range n)).countP (fun π =>
      (π.take (card n A)).all (fun i => A.testBit i) &&
      (((π.drop (card n A)).take (card n B - card n A)).all (fun i => B.testBit i) &&
       (((π.drop (card n A)).drop (card n B - card n A)).take (card n D - card n B)).all (fun i => D.testBit i))) = _ at h1
  rw [h1]
  let l₁ := (List.range n).filter (fun i => !A.testBit i)
  have hc1 : l₁.countP (fun i => B.testBit i) = card n B - card n A := countP_filter_subset hAB
  have h2 := count_perms_split_prefix l₁ (fun i => B.testBit i)
    (fun r2 => (r2.take (card n D - card n B)).all (fun i => D.testBit i))
  rw [hc1] at h2
  rw [h2]
  have hl2_eq : l₁.filter (fun i => !B.testBit i) = (List.range n).filter (fun i => !B.testBit i) := by
    dsimp only [l₁]
    rw [List.filter_filter]
    apply List.filter_congr
    intro i hi
    have hilt : i < n := List.mem_range.mp hi
    cases hBi : B.testBit i
    · cases hAi : A.testBit i
      · rfl
      · have := hAB i hilt hAi; rw [hBi] at this; exact absurd this (by decide)
    · simp
  rw [hl2_eq]
  let l₂ := (List.range n).filter (fun i => !B.testBit i)
  have hc2 : l₂.countP (fun i => D.testBit i) = card n D - card n B := countP_filter_subset hBD
  have h3 := count_perms_split_prefix l₂ (fun i => D.testBit i) (fun _ => true)
  simp only [Bool.and_true, List.countP_true, perms_length] at h3
  rw [hc2] at h3
  rw [h3, length_filter_not_subset hBD]
  simp only [Nat.mul_assoc]
  rfl

/-- Position-mask alignment: at every index where pos[j] = true, p(pi[j]) = true. -/
def posAligned {α : Type} (p : α → Bool) : List Bool → List α → Bool
  | [], [] => true
  | b :: bs, x :: xs => (!b || p x) && posAligned p bs xs
  | _, _ => false

theorem posAligned_countP_le {α : Type} (p : α → Bool) :
    ∀ (bs : List Bool) (π : List α), posAligned p bs π = true → bs.countP id ≤ π.countP p
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h => by simp [posAligned] at h
  | _ :: _, [], h => by simp [posAligned] at h
  | b :: bs, x :: xs, h => by
    simp only [posAligned, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have ih := posAligned_countP_le p bs xs h.2
    simp only [List.countP_cons, id_eq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · rcases h.1 with hc | hpx
      · exact absurd hc (by decide)
      · simp [hpx, ih]

theorem countP_id_le_length (bs : List Bool) : bs.countP id ≤ bs.length :=
  List.countP_le_length

/-- Master Position-Mask Permutation Counting Theorem:
    For any position mask pos of length l.length with pos.countP id = l.countP p,
    exactly k! * (m - k)! permutations of l are pos-aligned with p. -/
theorem count_permsAux_posMask {α : Type} (p : α → Bool) :
    ∀ (pos : List Bool) (l : List α),
      l.length = pos.length → l.countP p = pos.countP id →
      (permsAux pos.length l).countP (posAligned p pos)
        = fact (pos.countP id) * fact (pos.length - pos.countP id)
  | [], l, hl, _ => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    simp [permsAux, posAligned, fact]
  | b :: bs, l, hl, hk => by
    simp only [List.length_cons] at hl
    simp only [List.length_cons, permsAux, countP_flatMap]
    cases b with
    | true =>
      simp only [List.countP_cons, id_eq, ↓reduceIte] at hk ⊢
      have hcongr : listSum (List.range l.length) (fun i =>
          (match l[i]? with
          | none => []
          | some x => (permsAux bs.length (l.eraseIdx i)).map (x :: ·)).countP
            (posAligned p (true :: bs)))
          = listSum (List.range l.length) (fun i =>
            match l[i]? with
            | none => 0
            | some x => if p x then fact (bs.countP id) * fact (bs.length - bs.countP id) else 0) := by
        apply listSum_congr
        intro i hi
        have hilt : i < l.length := List.mem_range.mp hi
        rw [List.getElem?_eq_getElem hilt]
        simp only [List.countP_map]
        cases hpx : p l[i]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply countP_eq_zero_of_all_false
          intro π' _
          simp [posAligned, hpx]
        · simp only [↓reduceIte]
          have hel : (l.eraseIdx i).length = bs.length := by
            rw [List.length_eraseIdx_of_lt hilt, hl]; omega
          have hck : (l.eraseIdx i).countP p = bs.countP id := by
            have hce := countP_eraseIdx p l i hilt
            rw [hpx, hk] at hce
            simp at hce
            omega
          have ih := count_permsAux_posMask p bs (l.eraseIdx i) hel hck
          have hfn : (posAligned p (true :: bs) ∘ (l[i] :: ·)) = posAligned p bs := by
            funext π'
            simp [posAligned, hpx]
          rw [hfn, ih]
      rw [hcongr, listSum_range_getElem_const, hk]
      have hsub : bs.length + 1 - (bs.countP id + 1) = bs.length - bs.countP id := by omega
      rw [hsub, fact_succ, Nat.mul_assoc]
    | false =>
      simp only [List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hk ⊢
      have hcongr : listSum (List.range l.length) (fun i =>
          (match l[i]? with
          | none => []
          | some x => (permsAux bs.length (l.eraseIdx i)).map (x :: ·)).countP
            (posAligned p (false :: bs)))
          = listSum (List.range l.length) (fun i =>
            match l[i]? with
            | none => 0
            | some x => if !p x then fact (bs.countP id) * fact (bs.length - bs.countP id) else 0) := by
        apply listSum_congr
        intro i hi
        have hilt : i < l.length := List.mem_range.mp hi
        rw [List.getElem?_eq_getElem hilt]
        simp only [List.countP_map]
        have hel : (l.eraseIdx i).length = bs.length := by
          rw [List.length_eraseIdx_of_lt hilt, hl]; omega
        cases hpx : p l[i]
        · simp only [Bool.not_false, ↓reduceIte]
          have hck : (l.eraseIdx i).countP p = bs.countP id := by
            have hce := countP_eraseIdx p l i hilt
            rw [hpx, hk] at hce
            simp at hce
            omega
          have ih := count_permsAux_posMask p bs (l.eraseIdx i) hel hck
          have hfn : (posAligned p (false :: bs) ∘ (l[i] :: ·)) = posAligned p bs := by
            funext π'
            simp [posAligned]
          rw [hfn, ih]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply countP_eq_zero_of_all_false
          intro π' hπ'
          simp only [Function.comp_def, posAligned, Bool.not_false, Bool.true_or, Bool.true_and]
          cases hal : posAligned p bs π'
          · rfl
          · have hle := posAligned_countP_le p bs π' hal
            have hπc := permsAux_mem_countP p bs.length (l.eraseIdx i) hel π' hπ'
            have hce := countP_eraseIdx p l i hilt
            rw [hpx, hk] at hce
            simp at hce
            omega
      rw [hcongr, listSum_range_getElem_const]
      have hnotc : l.countP (fun x => !p x) = bs.length + 1 - bs.countP id := by
        have hsplit : ∀ (xs : List α), xs.countP p + xs.countP (fun x => !p x) = xs.length := by
          intro xs
          induction xs with
          | nil => rfl
          | cons a t ih =>
            simp only [List.countP_cons, List.length_cons]
            cases p a <;> simp <;> omega
        have hs := hsplit l
        omega
      have hkle : bs.countP id ≤ bs.length := countP_id_le_length bs
      have hsub : bs.length + 1 - bs.countP id = (bs.length - bs.countP id) + 1 := by omega
      rw [hnotc, hsub, fact_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm]

theorem count_perms_posMask {α : Type} (p : α → Bool) (pos : List Bool) (l : List α)
    (hl : l.length = pos.length) (hk : l.countP p = pos.countP id) :
    (perms l).countP (posAligned p pos)
      = fact (pos.countP id) * fact (pos.length - pos.countP id) := by
  unfold perms
  rw [hl]
  exact count_permsAux_posMask p pos l hl hk

theorem posAligned_iff_getElem {α : Type} (p : α → Bool) :
    ∀ (bs : List Bool) (π : List α) (h : bs.length = π.length),
      (posAligned p bs π = true ↔ ∀ (j : Nat) (hj : j < bs.length), bs[j] = true → p (π[j]'(h ▸ hj)) = true)
  | [], [], _ => ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b :: bs, x :: xs, h => by
    have hlen : bs.length = xs.length := Nat.succ.inj h
    have ih := posAligned_iff_getElem p bs xs hlen
    unfold posAligned
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ih]
    constructor
    · intro ⟨hb, hrest⟩ j hj hbj
      cases j with
      | zero =>
        change b = true at hbj
        change p x = true
        rcases hb with hbf | hpx
        · rw [hbj] at hbf; exact absurd hbf (by decide)
        · exact hpx
      | succ j' =>
        exact hrest j' (Nat.lt_of_succ_lt_succ hj) hbj
    · intro hall
      constructor
      · cases hb : b
        · left; rfl
        · right; exact hall 0 (Nat.succ_pos _) hb
      · intro j hj hbj
        exact hall (j + 1) (Nat.succ_lt_succ hj) hbj

/-- Maximal chain comparability: if two subsets A and B both lie on a maximal chain pi
    with |A| <= |B|, then A subseteq B. -/
theorem onChain_subset_of_card_le {n A B : Nat} {π : List Nat}
    (hπ : π ∈ perms (List.range n))
    (hA : onChain n A π = true) (hB : onChain n B π = true)
    (hcard : card n A ≤ card n B) : subsetOf n A B := by
  intro x hx hAx
  have hxπ : x ∈ π := (mem_perms_range_iff hπ x).mpr hx
  have hlen : π.length = n := mem_perms_range_length hπ
  have hkA : card n A ≤ π.length := by rw [hlen]; exact card_le_n n A
  have htake_len : (π.take (card n A)).length = card n A := List.length_take_of_le hkA
  have htake_all : ∀ y ∈ π.take (card n A), A.testBit y = true :=
    List.all_eq_true.mp hA
  have htake_count : (π.take (card n A)).countP (fun i => A.testBit i) = card n A := by
    rw [List.countP_eq_length.mpr htake_all, htake_len]
  have hfull_count : π.countP (fun i => A.testBit i) = card n A :=
    mem_perms_range_countP hπ (fun i => A.testBit i)
  have hsplit : π.take (card n A) ++ π.drop (card n A) = π := List.take_append_drop _ _
  have hdrop_count : (π.drop (card n A)).countP (fun i => A.testBit i) = 0 := by
    have hc : (π.take (card n A)).countP (fun i => A.testBit i) +
              (π.drop (card n A)).countP (fun i => A.testBit i) =
              π.countP (fun i => A.testBit i) := by
      rw [← List.countP_append, hsplit]
    omega
  have hx_in_takeA : x ∈ π.take (card n A) := by
    rw [← hsplit, List.mem_append] at hxπ
    rcases hxπ with hin | hdrop
    · exact hin
    · have hzero := all_false_of_countP_eq_zero hdrop_count x hdrop
      rw [hAx] at hzero
      exact absurd hzero (by decide)
  have hx_in_takeB : x ∈ π.take (card n B) := by
    have hsum : card n A + (card n B - card n A) = card n B := by omega
    rw [← hsum, take_add_eq, List.mem_append]
    exact Or.inl hx_in_takeA
  exact List.all_eq_true.mp hB x hx_in_takeB

/-- Any two subsets lying on the same maximal chain are comparable. -/
theorem onChain_comparable {n A B : Nat} {π : List Nat}
    (hπ : π ∈ perms (List.range n))
    (hA : onChain n A π = true) (hB : onChain n B π = true) :
    subsetOf n A B ∨ subsetOf n B A := by
  by_cases h : card n A ≤ card n B
  · exact Or.inl (onChain_subset_of_card_le hπ hA hB h)
  · exact Or.inr (onChain_subset_of_card_le hπ hB hA (by omega))

end ExtremalSetTheory
