/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
Choice-free, Init-only foundations for universal algebraic coding theory:
words over finite alphabets Fin q, Hamming metric, finite list combinatorics,
binomial coefficients, and Hamming ball volumes.
-/

namespace CodingTheory

/-! ### Part 1: Choice-free finite list combinatorics -/

/-- Erase the first occurrence of `a` from `l` using structural `DecidableEq`. -/
def eraseElem {α : Type u} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseElem a xs

theorem mem_eraseElem_of_ne {α : Type u} [DecidableEq α] {a x : α} {l : List α}
    (hx : x ∈ l) (hne : x ≠ a) : x ∈ eraseElem a l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [eraseElem]
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      cases hx with
      | head => exact absurd hya hne
      | tail _ hmem => exact hmem
    · simp only [hya, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem mem_of_mem_eraseElem {α : Type u} [DecidableEq α] {a x : α} {l : List α}
    (hx : x ∈ eraseElem a l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [eraseElem] at hx
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte] at hx
      exact List.Mem.tail _ hx
    · simp only [hya, ↓reduceIte] at hx
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem length_eraseElem_of_mem {α : Type u} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (eraseElem a l).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    simp only [eraseElem]
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte, List.length_cons]
    · simp only [hya, ↓reduceIte, List.length_cons]
      cases ha with
      | head => exact absurd rfl hya
      | tail _ hmem =>
        have h := ih hmem
        exact congrArg (· + 1) h

theorem nodup_eraseElem {α : Type u} [DecidableEq α] {a : α} {l : List α}
    (hnd : l.Nodup) : (eraseElem a l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    have ⟨hy_not_in, hys_nd⟩ := List.nodup_cons.mp hnd
    simp only [eraseElem]
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      exact hys_nd
    · simp only [hya, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih hys_nd⟩
      intro hmem
      exact hy_not_in (mem_of_mem_eraseElem hmem)

theorem perm_cons_eraseElem {α : Type u} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (a :: eraseElem a l).Perm l := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    simp only [eraseElem]
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      exact List.Perm.refl _
    · simp only [hya, ↓reduceIte]
      cases ha with
      | head => exact absurd rfl hya
      | tail _ hmem =>
        exact (List.Perm.swap y a (eraseElem a ys)).trans (List.Perm.cons y (ih hmem))

/-- Pigeonhole cardinality bound: any duplicate-free list contained in `l2`
has length at most `l2.length`. -/
theorem nodup_length_le_of_subset {α : Type u} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ⟨ha_not_in, hxs_nd⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ l2 := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ xs → x ∈ eraseElem a l2 := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_in (h ▸ hx)
      exact mem_eraseElem_of_ne (hsub x (List.Mem.tail _ hx)) hne
    have hle := ih hxs_nd hsub'
    have hlen := length_eraseElem_of_mem ha_in
    rw [List.length_cons, ← hlen]
    exact Nat.add_le_add_right hle 1

/-- If two duplicate-free lists have `l1 ⊆ l2` and equal lengths, then `l1` is a permutation of `l2`. -/
theorem nodup_perm_of_subset_eq_length {α : Type u} [DecidableEq α] {l1 l2 : List α}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hsub : ∀ x, x ∈ l1 → x ∈ l2) (hlen : l1.length = l2.length) :
    l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons _ _ =>
      rw [List.length_nil, List.length_cons] at hlen
      exact absurd hlen (Nat.zero_ne_add_one _)
  | cons a xs ih =>
    have ⟨ha_not_in, hxs_nd⟩ := List.nodup_cons.mp hnd1
    have ha_in : a ∈ l2 := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ xs → x ∈ eraseElem a l2 := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_in (h ▸ hx)
      exact mem_eraseElem_of_ne (hsub x (List.Mem.tail _ hx)) hne
    have hlen_er := length_eraseElem_of_mem ha_in
    have hlen' : xs.length = (eraseElem a l2).length := by
      rw [List.length_cons] at hlen
      exact Nat.add_right_cancel (hlen.trans hlen_er.symm)
    have hperm_tail := ih hxs_nd (nodup_eraseElem hnd2) hsub' hlen'
    exact (List.Perm.cons a hperm_tail).trans (perm_cons_eraseElem ha_in)

/-- Injective map on elements of a duplicate-free list preserves `Nodup`. -/
theorem nodup_map_of_injOn {α : Type u} {β : Type v} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have ⟨ha_not_in, hxs_nd⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs_nd (fun x hx y hy hxy =>
      hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy_in, hfy⟩
    have heq := hinj y (List.Mem.tail _ hy_in) a (List.Mem.head _) hfy
    exact ha_not_in (heq ▸ hy_in)

/-- Pairwise disjoint duplicate-free buckets flatten into a duplicate-free list. -/
theorem nodup_flatMap {α : Type u} {β : Type v} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hinner : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have ⟨ha_not_in, hxs_nd⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hinner a (List.Mem.head _), ?_, ?_⟩
    · exact ih hxs_nd
        (fun x hx => hinner x (List.Mem.tail _ hx))
        (fun x hx y hy hxy => hdisj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy)
    · intro z hza w hwb hzw
      subst hzw
      rw [List.mem_flatMap] at hwb
      rcases hwb with ⟨y, hy_in, hzy⟩
      have hne : a ≠ y := fun h => ha_not_in (h ▸ hy_in)
      exact hdisj a (List.Mem.head _) y (List.Mem.tail _ hy_in) hne z hza hzy

/-- Constant-size bucket flattening multiplies lengths. -/
theorem length_flatMap_const {α : Type u} {β : Type v} {l : List α} {f : α → List β} {k : Nat}
    (hlen : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, hlen a (List.Mem.head _),
        ih (fun x hx => hlen x (List.Mem.tail _ hx)), List.length_cons,
        Nat.succ_mul, Nat.add_comm]

theorem length_flatMap_le {α : Type u} {β : Type v} {l : List α} {f : α → List β} {k : Nat}
    (hlen : ∀ x ∈ l, (f x).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * k)]
    exact Nat.add_le_add (hlen a (List.Mem.head _)) (ih (fun x hx => hlen x (List.Mem.tail _ hx)))

/-- Choice-free membership invariance under `List.Perm`. -/
theorem perm_mem_iff {α : Type u} {l1 l2 : List α} (hp : l1.Perm l2) {x : α} :
    x ∈ l1 ↔ x ∈ l2 := by
  induction hp with
  | nil => exact Iff.rfl
  | cons a _ ih =>
    constructor
    · intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (ih.mp h')
    · intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (ih.mpr h')
  | swap a b l =>
    constructor
    · intro h
      cases h with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ h' =>
        cases h' with
        | head => exact List.Mem.head _
        | tail _ h'' => exact List.Mem.tail _ (List.Mem.tail _ h'')
    · intro h
      cases h with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ h' =>
        cases h' with
        | head => exact List.Mem.head _
        | tail _ h'' => exact List.Mem.tail _ (List.Mem.tail _ h'')
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `List.Perm` preserves sums of `Int` lists. -/
theorem sum_perm_int {l1 l2 : List Int} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    rw [← Int.add_assoc, ← Int.add_assoc, Int.add_comm y x]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_map_add_nat {α : Type u} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Nat.add_assoc, Nat.add_left_comm (g a), ← Nat.add_assoc]

theorem sum_map_add_int {α : Type u} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.add_assoc, Int.add_left_comm (g a), ← Int.add_assoc]

theorem sum_map_mul_left_int {α : Type u} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_map_mul_right_int {α : Type u} (l : List α) (f : α → Int) (c : Int) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem sum_map_const_nat {α : Type u} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem sum_map_const_int {α : Type u} (l : List α) (c : Int) :
    (l.map (fun _ => c)).sum = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]

theorem sum_map_congr {α : Type u} {β : Type v} [Add β] [Zero β] {l : List α} {f g : α → β}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sum_map_le_nat {α : Type u} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem sum_map_swap_int {α : Type u} {β : Type v} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
      (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l2 with
    | nil => rfl
    | cons b bs ih2 =>
      rw [List.map_cons, List.sum_cons, ← ih2, Int.add_zero]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add_int]

theorem sum_map_filter_ite_int {α : Type u} (l : List α) (p : α → Bool) (f : α → Int) :
    (l.map (fun x => if p x then f x else 0)).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
    · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]

/-! ### Part 2: Finite alphabet enumeration `Fin q` -/

theorem finRange_length (q : Nat) : (List.finRange q).length = q :=
  List.length_finRange

theorem finRange_mem {q : Nat} (a : Fin q) : a ∈ List.finRange q :=
  List.mem_finRange a

theorem finRange_nodup (q : Nat) : (List.finRange q).Nodup :=
  List.nodup_finRange q

/-! ### Part 3: Length-indexed `q`-ary words and the Hamming metric -/

/-- A word of length `n` over the finite alphabet `Fin q`. -/
inductive Word (q : Nat) : Nat → Type where
  | nil : Word q 0
  | cons : Fin q → Word q n → Word q (n + 1)

namespace Word

/-- Constructive decidable equality on `Word q n`. -/
def wordDecEq {q : Nat} : ∀ {n : Nat} (u v : Word q n), Decidable (u = v)
  | 0, .nil, .nil => isTrue rfl
  | _ + 1, .cons a u, .cons b v =>
    match instDecidableEqFin _ a b with
    | isFalse hne => isFalse (fun h => by cases h; exact hne rfl)
    | isTrue rfl =>
      match wordDecEq u v with
      | isFalse hne => isFalse (fun h => by cases h; exact hne rfl)
      | isTrue rfl => isTrue rfl

instance {q n : Nat} : DecidableEq (Word q n) := wordDecEq

/-- Enumerate all `q^n` words of length `n` over `Fin q`. -/
def allWords (q : Nat) : (n : Nat) → List (Word q n)
  | 0 => [.nil]
  | n + 1 => (List.finRange q).flatMap (fun a => (allWords q n).map (Word.cons a))

theorem allWords_length (q n : Nat) : (allWords q n).length = q ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords]
    rw [length_flatMap_const (k := q ^ n)]
    · rw [finRange_length, Nat.pow_succ, Nat.mul_comm]
    · intro a _
      rw [List.length_map, ih]

theorem allWords_mem {q n : Nat} (w : Word q n) : w ∈ allWords q n := by
  induction w with
  | nil => exact List.Mem.head _
  | cons a u ih =>
    simp only [allWords, List.mem_flatMap, List.mem_map]
    exact ⟨a, finRange_mem a, u, ih, rfl⟩

theorem allWords_nodup (q n : Nat) : (allWords q n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords]
    refine nodup_flatMap (finRange_nodup q) ?_ ?_
    · intro a _
      exact nodup_map_of_injOn ih (fun x _ y _ h => by cases h; rfl)
    · intro a _ b _ hab z hza hzb
      rw [List.mem_map] at hza hzb
      rcases hza with ⟨u, _, rfl⟩
      rcases hzb with ⟨v, _, hEq⟩
      cases hEq
      exact hab rfl

/-- Exact Hamming distance between two words of equal length. -/
def hammingDist {q : Nat} : {n : Nat} → Word q n → Word q n → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons a u, .cons b v => (if a = b then 0 else 1) + hammingDist u v

theorem hammingDist_self {q : Nat} : ∀ {n : Nat} (u : Word q n), hammingDist u u = 0
  | 0, .nil => rfl
  | _ + 1, .cons a u => by simp [hammingDist, hammingDist_self u]

theorem hammingDist_eq_zero_iff {q : Nat} :
    ∀ {n : Nat} (u v : Word q n), hammingDist u v = 0 ↔ u = v
  | 0, .nil, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, .cons a u, .cons b v => by
    constructor
    · intro h
      simp only [hammingDist] at h
      have h1 : (if a = b then 0 else 1) = 0 := Nat.eq_zero_of_add_eq_zero_right h
      have h2 : hammingDist u v = 0 := Nat.eq_zero_of_add_eq_zero_left h
      have hab : a = b := by
        by_cases hEq : a = b
        · exact hEq
        · simp [hEq] at h1
      have huv : u = v := (hammingDist_eq_zero_iff u v).mp h2
      rw [hab, huv]
    · intro h
      rw [h]
      exact hammingDist_self _

theorem hammingDist_symm {q : Nat} :
    ∀ {n : Nat} (u v : Word q n), hammingDist u v = hammingDist v u
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a u, .cons b v => by
    simp only [hammingDist]
    rw [hammingDist_symm u v]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := fun h => hab h.symm
      simp [hab, hba]

theorem hammingDist_triangle {q : Nat} :
    ∀ {n : Nat} (u v w : Word q n), hammingDist u w ≤ hammingDist u v + hammingDist v w
  | 0, .nil, .nil, .nil => Nat.le_refl 0
  | _ + 1, .cons a u, .cons b v, .cons c w => by
    simp only [hammingDist]
    have htail := hammingDist_triangle u v w
    have hhead : (if a = c then 0 else 1) ≤ (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
      by_cases hac : a = c
      · simp [hac]
      · simp only [hac, ↓reduceIte]
        by_cases hab : a = b
        · subst hab
          simp [hac]
        · simp [hab]
    have hsum := Nat.add_le_add hhead htail
    have hrhs :
        ((if a = b then 0 else 1) + (if b = c then 0 else 1)) + (hammingDist u v + hammingDist v w) =
          ((if a = b then 0 else 1) + hammingDist u v) + ((if b = c then 0 else 1) + hammingDist v w) := by
      rw [Nat.add_assoc, Nat.add_left_comm (if b = c then 0 else 1) (hammingDist u v), ← Nat.add_assoc]
    rw [hrhs] at hsum
    exact hsum

theorem hammingDist_le_len {q : Nat} :
    ∀ {n : Nat} (u v : Word q n), hammingDist u v ≤ n
  | 0, .nil, .nil => Nat.le_refl 0
  | n + 1, .cons a u, .cons b v => by
    simp only [hammingDist]
    have htail := hammingDist_le_len u v
    have hhead : (if a = b then 0 else 1) ≤ 1 := by
      by_cases hab : a = b <;> simp [hab]
    rw [Nat.add_comm n 1]
    exact Nat.add_le_add hhead htail

/-- A duplicate-free code `C` of length `n` over `Fin q` has minimum distance at least `d`. -/
def HasMinDist {q n : Nat} (C : List (Word q n)) (d : Nat) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

end Word

/-! ### Part 4: Binomial coefficients and Hamming ball volumes -/

/-- Exact binomial coefficient `choose n k` defined via Pascal's recursion. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_left (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n (k + 1) + choose n k := rfl

/-- Exact Hamming ball volume `V_q(n, t) = ∑_{i=0}^t C(n, i) (q - 1)^i`. -/
def ballVolume (q n : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => ballVolume q n t + choose n (t + 1) * (q - 1) ^ (t + 1)

theorem ballVolume_zero_radius (q n : Nat) : ballVolume q n 0 = 1 := rfl

theorem ballVolume_zero_len (q t : Nat) : ballVolume q 0 t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ballVolume, choose, ih]

theorem ballVolume_pos (q n t : Nat) : 1 ≤ ballVolume q n t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ t ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem ballVolume_mono (q n : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    ballVolume q n t1 ≤ ballVolume q n t2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Exact Pascal recurrence for Hamming ball volumes:
`V_q(n + 1, t + 1) = V_q(n, t + 1) + (q - 1) * V_q(n, t)`. -/
theorem ballVolume_succ_succ (q n t : Nat) :
    ballVolume q (n + 1) (t + 1) = ballVolume q n (t + 1) + (q - 1) * ballVolume q n t := by
  induction t with
  | zero =>
    simp only [ballVolume, choose_succ_succ, choose_zero_right]
    rw [Nat.pow_one, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.add_assoc]
  | succ t ih =>
    change ballVolume q (n + 1) (t + 1) + choose (n + 1) (t + 2) * (q - 1) ^ (t + 2) =
      (ballVolume q n (t + 1) + choose n (t + 2) * (q - 1) ^ (t + 2)) +
        (q - 1) * (ballVolume q n t + choose n (t + 1) * (q - 1) ^ (t + 1))
    rw [ih, choose_succ_succ, Nat.add_mul, Nat.mul_add]
    have hpow : (q - 1) ^ (t + 2) = (q - 1) * (q - 1) ^ (t + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hterm : choose n (t + 1) * (q - 1) ^ (t + 2) =
        (q - 1) * (choose n (t + 1) * (q - 1) ^ (t + 1)) := by
      rw [hpow, Nat.mul_left_comm]
    rw [hterm]
    rw [Nat.add_assoc (ballVolume q n (t + 1)),
        Nat.add_left_comm ((q - 1) * ballVolume q n t) (choose n (t + 2) * (q - 1) ^ (t + 2)),
        ← Nat.add_assoc (ballVolume q n (t + 1)),
        Nat.add_assoc]

end CodingTheory
