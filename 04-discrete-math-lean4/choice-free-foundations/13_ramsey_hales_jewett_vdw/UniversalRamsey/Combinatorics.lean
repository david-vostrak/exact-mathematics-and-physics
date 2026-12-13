-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  UniversalRamsey.Combinatorics
  Choice-free Init-only foundations: binomial coefficients, list partitioning,
  strictly increasing chains, constructive Fin pigeonhole principles, and
  bijective finite-word / finite-function encodings.
-/

namespace UniversalRamsey

/-- Pascal-triangle binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
      rw [binom_succ_succ, binom_eq_zero_of_lt h1, binom_eq_zero_of_lt h2]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [binom_succ_succ, binom_zero_right, binom_one_right n]
      exact Nat.add_comm 1 n

theorem binom_pos : ∀ {n k : Nat}, k ≤ n → 0 < binom n k
  | n, 0, _ => by rw [binom_zero_right]; exact Nat.zero_lt_one
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
      have hk : k ≤ n := Nat.le_of_succ_le_succ h
      have hpos : 0 < binom n k := binom_pos hk
      rw [binom_succ_succ]
      exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)

theorem binom_mono_left : ∀ {n m k : Nat}, n ≤ m → binom n k ≤ binom m k
  | _, _, 0, _ => by rw [binom_zero_right, binom_zero_right]; exact Nat.le_refl 1
  | 0, _, _ + 1, _ => by rw [binom_zero_left]; exact Nat.zero_le _
  | _ + 1, 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, k + 1, h => by
      have hnm : n ≤ m := Nat.le_of_succ_le_succ h
      rw [binom_succ_succ, binom_succ_succ]
      exact Nat.add_le_add (binom_mono_left hnm) (binom_mono_left hnm)

theorem binom_symm : ∀ {n k : Nat}, k ≤ n → binom n (n - k) = binom n k
  | 0, 0, _ => rfl
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, 0, _ => by
      rw [Nat.sub_zero, binom_self, binom_zero_right]
  | n + 1, k + 1, h => by
      by_cases hEq : k = n
      · subst hEq
        rw [Nat.sub_self, binom_zero_right, binom_self]
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ h) hEq
        have hsub : n + 1 - (k + 1) = (n - k - 1) + 1 := by omega
        have hsub2 : n - k = (n - k - 1) + 1 := by omega
        rw [hsub, binom_succ_succ, binom_succ_succ]
        have h1 : binom n (n - (k + 1)) = binom n (k + 1) := binom_symm (Nat.succ_le_of_lt hlt)
        have h2 : binom n (n - k) = binom n k := binom_symm (Nat.le_of_lt hlt)
        have heq1 : n - k - 1 = n - (k + 1) := by omega
        have heq2 : n - (k + 1) + 1 = n - k := by omega
        rw [heq1, h1, heq2, h2]
        exact Nat.add_comm _ _

/-- Length of a list equals the sum of lengths of a boolean filter and its complement. -/
theorem length_filter_add_not {α : Type u} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length
  | [] => rfl
  | x :: xs => by
      cases hx : p x with
      | true =>
          simp [List.filter, hx]
          have ih := length_filter_add_not p xs
          omega
      | false =>
          simp [List.filter, hx]
          have ih := length_filter_add_not p xs
          omega

/-- Binary pigeonhole on list filtering. -/
theorem pigeonhole_filter_binary {α : Type u} (p : α → Bool) (L : List α) (a b : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hL : a + b - 1 ≤ L.length) :
    a ≤ (L.filter p).length ∨ b ≤ (L.filter (fun x => !p x)).length := by
  have hsum := length_filter_add_not p L
  by_cases h : a ≤ (L.filter p).length
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- Filtering preserves `List.Pairwise`. -/
theorem pairwise_filter {α : Type u} {R : α → α → Prop} (p : α → Bool) :
    ∀ {L : List α}, List.Pairwise R L → List.Pairwise R (L.filter p)
  | [], _ => List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx hxs => by
      cases hpx : p x with
      | true =>
          simp only [List.filter, hpx]
          refine List.Pairwise.cons ?_ (pairwise_filter p hxs)
          intro y hy
          exact hx y (List.mem_filter.mp hy).1
      | false =>
          simp only [List.filter, hpx]
          exact pairwise_filter p hxs

/-- Helper: `List.range` elements are strictly increasing. -/
private theorem pairwise_lt_rangeAux : ∀ (n m : Nat),
    List.Pairwise (· < ·) (List.range' m n)
  | 0, _ => List.Pairwise.nil
  | n + 1, m => by
      simp only [List.range']
      refine List.Pairwise.cons ?_ (pairwise_lt_rangeAux n (m + 1))
      intro y hy
      rcases List.mem_range'.mp hy with ⟨i, _, hyEq⟩
      rw [hyEq]
      omega

theorem pairwise_lt_range (n : Nat) : List.Pairwise (· < ·) (List.range n) := by
  rw [List.range_eq_range']
  exact pairwise_lt_rangeAux n 0

/-- If `L` is pairwise strictly ordered by `R` (irreflexive/asymmetric) and `x ∈ L`,
    removing `x` strictly decreases length. Here we use a simple filter removal. -/
theorem mem_of_pairwise_lt_head_ne {x y : Nat} {xs : List Nat}
    (h : List.Pairwise (· < ·) (x :: xs)) (hy : y ∈ xs) : x < y :=
  (List.pairwise_cons.mp h).1 y hy

/-- Strictly increasing `Nat` list satisfies `∀ u ∈ L, ∀ v ∈ L, u < v → ...` via head/tail. -/
theorem pairwise_lt_append_singleton {L : List Nat} {x : Nat}
    (hL : List.Pairwise (· < ·) L) (hx : ∀ y ∈ L, y < x) :
    List.Pairwise (· < ·) (L ++ [x]) := by
  induction L with
  | nil => exact List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil
  | cons a as ih =>
      rcases List.pairwise_cons.mp hL with ⟨ha, has⟩
      refine List.pairwise_cons.mpr ⟨?_, ih has (fun y hy => hx y (List.mem_cons_of_mem a hy))⟩
      intro y hy
      rcases List.mem_append.mp hy with hyas | hyx
      · exact ha y hyas
      · simp only [List.mem_singleton] at hyx
        subst hyx
        exact hx a (List.mem_cons_self)

/-- Constructive decidable bounded existential over `Fin n` (zero `Classical.choice`). -/
def finSearch {n : Nat} (p : Fin n → Bool) : Option (Fin n) :=
  match n with
  | 0 => none
  | m + 1 =>
      if p ⟨0, Nat.zero_lt_succ m⟩ = true then
        some ⟨0, Nat.zero_lt_succ m⟩
      else
        match finSearch (fun i : Fin m => p i.succ) with
        | some j => some j.succ
        | none => none

theorem finSearch_some {n : Nat} (p : Fin n → Bool) {i : Fin n}
    (h : finSearch p = some i) : p i = true := by
  induction n with
  | zero => cases h
  | succ m ih =>
      unfold finSearch at h
      split at h
      · rename_i hp0
        injection h with hi
        subst hi
        exact hp0
      · split at h
        · rename_i j hj
          injection h with hi
          subst hi
          exact ih (fun x : Fin m => p x.succ) hj
        · cases h

theorem finSearch_none {n : Nat} (p : Fin n → Bool)
    (h : finSearch p = none) : ∀ i : Fin n, p i = false := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
      unfold finSearch at h
      split at h
      · cases h
      · rename_i hp0
        split at h
        · cases h
        · rename_i hsub
          intro i
          cases i using Fin.cases with
          | zero =>
              cases h0 : p 0 with
              | false => rfl
              | true => exact absurd h0 hp0
          | succ j =>
              exact ih (fun x : Fin m => p x.succ) hsub j

/-- Decidable dichotomy on `Fin n` without `Classical.choice`. -/
theorem fin_dec_exists {n : Nat} (p : Fin n → Bool) :
    (∃ i : Fin n, p i = true) ∨ (∀ i : Fin n, p i = false) := by
  cases h : finSearch p with
  | some i => exact Or.inl ⟨i, finSearch_some p h⟩
  | none => exact Or.inr (finSearch_none p h)

/-- Punch out a forbidden value `v` from `Fin (n + 1)` into `Fin n`. -/
def punchOut {n : Nat} (v x : Fin (n + 1)) (h : x ≠ v) : Fin n :=
  if hlt : x.val < v.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ v.val := fun heq => h (Fin.ext heq)
      omega⟩

theorem punchOut_inj {n : Nat} (v x y : Fin (n + 1)) (hx : x ≠ v) (hy : y ≠ v)
    (heq : punchOut v x hx = punchOut v y hy) : x = y := by
  have hval : (punchOut v x hx).val = (punchOut v y hy).val := congrArg Fin.val heq
  have hnx : x.val ≠ v.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ v.val := fun h => hy (Fin.ext h)
  by_cases h1 : x.val < v.val <;> by_cases h2 : y.val < v.val <;>
    simp only [punchOut, h1, h2, dite_true, dite_false] at hval <;>
    exact Fin.ext (by omega)

/-- Constructive Pigeonhole Principle on `Fin`: any map `Fin (n + 1) → Fin n`
    has a strict collision `a < b` with `f a = f b`. -/
theorem fin_pigeonhole_lt : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ a b : Fin (n + 1), a.val < b.val ∧ f a = f b
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f => by
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let v : Fin (n + 1) := f last
      let p : Fin (n + 1) → Bool := fun i => decide (f i.castSucc = v)
      cases fin_dec_exists p with
      | inl hhit =>
          rcases hhit with ⟨i, hi⟩
          have heq : f i.castSucc = v := of_decide_eq_true hi
          exact ⟨i.castSucc, last, i.isLt, heq⟩
      | inr hmiss =>
          have hne : ∀ i : Fin (n + 1), f i.castSucc ≠ v := by
            intro i heq
            have ht : p i = true := decide_eq_true heq
            have hf : p i = false := hmiss i
            rw [ht] at hf
            cases hf
          let g : Fin (n + 1) → Fin n := fun i => punchOut v (f i.castSucc) (hne i)
          rcases fin_pigeonhole_lt g with ⟨a, b, hab, hgab⟩
          have hfab : f a.castSucc = f b.castSucc :=
            punchOut_inj v (f a.castSucc) (f b.castSucc) (hne a) (hne b) hgab
          exact ⟨a.castSucc, b.castSucc, hab, hfab⟩

/-- Generalized Pigeonhole Principle: any map `Fin m → Fin n` with `n < m` has a collision. -/
theorem fin_pigeonhole_of_lt {m n : Nat} (h : n < m) (f : Fin m → Fin n) :
    ∃ a b : Fin m, a.val < b.val ∧ f a = f b := by
  let f' : Fin (n + 1) → Fin n := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  rcases fin_pigeonhole_lt f' with ⟨a, b, hab, hfab⟩
  exact ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt h⟩, ⟨b.val, Nat.lt_of_lt_of_le b.isLt h⟩, hab, hfab⟩

/-- Positivity of `b ^ e` when `0 < b`. -/
theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) : ∀ e : Nat, 0 < b ^ e
  | 0 => Nat.zero_lt_one
  | e + 1 => by
      rw [Nat.pow_succ]
      exact Nat.mul_pos (pow_pos_of_pos hb e) hb

/-- Mixed-radix step bound: if `a < b` and `q < B`, then `a + b * q < b * B`. -/
theorem mul_add_lt_mul {a b q B : Nat} (ha : a < b) (hq : q < B) :
    a + b * q < b * B := by
  have h1 : b * q + b ≤ b * B := by
    have : q + 1 ≤ B := hq
    calc b * q + b = b * (q + 1) := by rw [Nat.mul_succ]
      _ ≤ b * B := Nat.mul_le_mul_left b this
  omega

/-- Injectivity of mixed-radix packing `a + b * q` when `a < b`. -/
theorem mul_add_inj {a1 a2 b q1 q2 : Nat} (h1 : a1 < b) (h2 : a2 < b)
    (heq : a1 + b * q1 = a2 + b * q2) : a1 = a2 ∧ q1 = q2 := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a1) h1
  have hmod : a1 = a2 := by
    have m1 : (a1 + b * q1) % b = a1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have m2 : (a2 + b * q2) % b = a2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    rw [← m1, heq, m2]
  have hdiv : q1 = q2 := by
    have d1 : (a1 + b * q1) / b = q1 := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h1, Nat.zero_add]
    have d2 : (a2 + b * q2) / b = q2 := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h2, Nat.zero_add]
    rw [← d1, heq, d2]
  exact ⟨hmod, hdiv⟩

/-- Bijective encoding of functions `Fin A → Fin c` into `Fin (c ^ A)`. -/
def encodeFun {c : Nat} : ∀ {A : Nat}, (Fin A → Fin c) → Fin (c ^ A)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | A + 1, g =>
      let head := g ⟨0, Nat.zero_lt_succ A⟩
      let tail := encodeFun (fun i : Fin A => g i.succ)
      ⟨head.val + c * tail.val,
        calc head.val + c * tail.val
            < c * c ^ A := mul_add_lt_mul head.isLt tail.isLt
          _ = c ^ A * c := Nat.mul_comm c (c ^ A)
          _ = c ^ (A + 1) := (Nat.pow_succ c A).symm⟩

theorem encodeFun_inj {c : Nat} : ∀ {A : Nat} {g1 g2 : Fin A → Fin c},
    encodeFun g1 = encodeFun g2 → ∀ i : Fin A, g1 i = g2 i
  | 0, _, _, _, i => Fin.elim0 i
  | A + 1, g1, g2, heq, i => by
      have hval : (encodeFun g1).val = (encodeFun g2).val := congrArg Fin.val heq
      simp only [encodeFun] at hval
      have hpair := mul_add_inj (g1 ⟨0, Nat.zero_lt_succ A⟩).isLt
        (g2 ⟨0, Nat.zero_lt_succ A⟩).isLt hval
      cases i using Fin.cases with
      | zero => exact Fin.ext hpair.1
      | succ j =>
          exact encodeFun_inj (Fin.ext hpair.2) j

/-- Choice-free cancellation of left multiplication in `<`. -/
theorem lt_of_mul_lt_mul_left_cf {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge =>
      have hmul : a * c ≤ a * b := Nat.mul_le_mul_left a hge
      exact absurd (Nat.lt_of_lt_of_le h hmul) (Nat.lt_irrefl _)

/-- Choice-free proof of `a < b * c -> a / b < c` (avoids `Classical.choice` in `Nat.div_lt_of_lt_mul`). -/
theorem div_lt_of_lt_mul_cf {a b c : Nat} (h : a < b * c) : a / b < c := by
  have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hle : b * (a / b) < b * c :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdm)) h
  exact lt_of_mul_lt_mul_left_cf hle

/-- Decoding `Fin (k ^ M)` back to a word `Fin M → Fin k`. -/
def decodeWord {k : Nat} (hk : 0 < k) : ∀ {M : Nat}, Fin (k ^ M) → (Fin M → Fin k)
  | 0, _, i => Fin.elim0 i
  | M + 1, x, i =>
      let digit : Fin k := ⟨x.val % k, Nat.mod_lt x.val hk⟩
      let rest : Fin (k ^ M) := ⟨x.val / k, by
        have hx : x.val < k * k ^ M :=
          Nat.lt_of_lt_of_eq x.isLt (by rw [Nat.pow_succ, Nat.mul_comm])
        exact div_lt_of_lt_mul_cf hx⟩
      Fin.cases digit (decodeWord hk rest) i

theorem decodeWord_encodeFun {k : Nat} (hk : 0 < k) : ∀ {M : Nat} (w : Fin M → Fin k) (i : Fin M),
    decodeWord hk (encodeFun w) i = w i
  | 0, _, i => Fin.elim0 i
  | M + 1, w, i => by
      cases i using Fin.cases with
      | zero =>
          apply Fin.ext
          change (encodeFun w).val % k = (w ⟨0, Nat.zero_lt_succ M⟩).val
          change ((w ⟨0, Nat.zero_lt_succ M⟩).val + k * (encodeFun (fun t : Fin M => w t.succ)).val) % k =
            (w ⟨0, Nat.zero_lt_succ M⟩).val
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (w ⟨0, Nat.zero_lt_succ M⟩).isLt]
      | succ j =>
          change decodeWord hk ⟨(encodeFun w).val / k, _⟩ j = w j.succ
          have hdiv : (encodeFun w).val / k = (encodeFun (fun t : Fin M => w t.succ)).val := by
            change ((w ⟨0, Nat.zero_lt_succ M⟩).val + k * (encodeFun (fun t : Fin M => w t.succ)).val) / k = _
            rw [Nat.add_mul_div_left _ _ hk,
                Nat.div_eq_of_lt (w ⟨0, Nat.zero_lt_succ M⟩).isLt, Nat.zero_add]
          have hlt : (encodeFun w).val / k < k ^ M := by
            rw [hdiv]
            exact (encodeFun (fun t : Fin M => w t.succ)).isLt
          have hrest : (⟨(encodeFun w).val / k, hlt⟩ : Fin (k ^ M)) =
              encodeFun (fun t : Fin M => w t.succ) := Fin.ext hdiv
          rw [hrest]
          exact decodeWord_encodeFun hk (fun t : Fin M => w t.succ) j

/-- Constructive Pigeonhole Principle on `c`-colorings of word spaces `[k]^M`:
    any `c ^ (k ^ M) + 1` colorings of `[k]^M` contain two identical colorings. -/
theorem fin_pigeonhole_word_colorings {k M c : Nat} (hk : 0 < k)
    (prof : Fin (c ^ (k ^ M) + 1) → (Fin M → Fin k) → Fin c) :
    ∃ a b : Fin (c ^ (k ^ M) + 1), a.val < b.val ∧ ∀ w : Fin M → Fin k, prof a w = prof b w := by
  let enc : Fin (c ^ (k ^ M) + 1) → Fin (c ^ (k ^ M)) :=
    fun a => encodeFun (fun idx : Fin (k ^ M) => prof a (decodeWord hk idx))
  rcases fin_pigeonhole_lt enc with ⟨a, b, hab, heq⟩
  refine ⟨a, b, hab, ?_⟩
  intro w
  have hidx := encodeFun_inj heq (encodeFun w)
  have hdw : decodeWord hk (encodeFun w) = w := funext (decodeWord_encodeFun hk w)
  rwa [hdw] at hidx

end UniversalRamsey
