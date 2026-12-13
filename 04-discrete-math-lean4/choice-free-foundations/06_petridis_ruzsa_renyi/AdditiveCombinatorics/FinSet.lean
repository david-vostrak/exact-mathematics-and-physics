-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AdditiveCombinatorics/FinSet.lean

  Choice-free, Init-only constructive finite sets (`FSet`), cardinality
  bijection/injection principles, finite sums, discrete Cauchy-Schwarz,
  weighted Cauchy-Schwarz, and constructive minimal-ratio subset selection.

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/

namespace AddComb

/-- Constructive duplicate-free finite set backed by a `List`. -/
structure FSet (α : Type u) where
  elems : List α
  nodup : elems.Nodup

namespace FSet

variable {α : Type u} {β : Type v} {γ : Type w}

def mem (x : α) (A : FSet α) : Prop := x ∈ A.elems

instance : Membership α (FSet α) where
  mem A x := x ∈ A.elems

theorem mem_iff {x : α} {A : FSet α} : x ∈ A ↔ x ∈ A.elems := Iff.rfl

instance [DecidableEq α] (x : α) (A : FSet α) : Decidable (x ∈ A) :=
  inferInstanceAs (Decidable (x ∈ A.elems))

def card (A : FSet α) : Nat := A.elems.length

def Subset (A B : FSet α) : Prop := ∀ x, x ∈ A → x ∈ B

instance : HasSubset (FSet α) where
  Subset := Subset

theorem subset_refl (A : FSet α) : A ⊆ A := fun _ hx => hx

theorem subset_trans {A B C : FSet α} (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C :=
  fun x hx => h2 x (h1 x hx)

def empty : FSet α := ⟨[], List.nodup_nil⟩

@[simp] theorem not_mem_empty (x : α) : x ∉ (empty : FSet α) := by
  simp [empty, mem_iff]

@[simp] theorem card_empty : (empty : FSet α).card = 0 := rfl

def singleton (a : α) : FSet α := ⟨[a], by simp⟩

@[simp] theorem mem_singleton {a x : α} : x ∈ singleton a ↔ x = a := by
  simp [singleton, mem_iff]

@[simp] theorem card_singleton (a : α) : (singleton a).card = 1 := rfl

/-- Constructive deduplication of a list preserving membership. -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: l =>
    let d := dedup l
    if a ∈ d then d else a :: d

theorem mem_dedup [DecidableEq α] {a : α} {l : List α} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    split
    · rename_i h
      constructor
      · intro ha; exact List.mem_cons_of_mem x (ih.mp ha)
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact h
        · exact ih.mpr ha'
    · simp only [List.mem_cons, ih]

theorem nodup_dedup [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

def ofList [DecidableEq α] (l : List α) : FSet α := ⟨dedup l, nodup_dedup l⟩

@[simp] theorem mem_ofList [DecidableEq α] {a : α} {l : List α} : a ∈ ofList l ↔ a ∈ l :=
  mem_dedup

def insert [DecidableEq α] (a : α) (A : FSet α) : FSet α :=
  if h : a ∈ A.elems then A else ⟨a :: A.elems, List.nodup_cons.mpr ⟨h, A.nodup⟩⟩

@[simp] theorem mem_insert [DecidableEq α] {a x : α} {A : FSet α} :
    x ∈ insert a A ↔ x = a ∨ x ∈ A := by
  unfold insert
  split
  · rename_i h
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact h
      · exact hx
  · simp [mem_iff]

theorem card_insert_of_not_mem [DecidableEq α] {a : α} {A : FSet α} (h : a ∉ A) :
    (insert a A).card = A.card + 1 := by
  have h' : a ∉ A.elems := h
  simp [insert, h', card]

theorem card_insert_of_mem [DecidableEq α] {a : α} {A : FSet α} (h : a ∈ A) :
    (insert a A).card = A.card := by
  have h' : a ∈ A.elems := h
  simp [insert, h', card]

def filter (p : α → Bool) (A : FSet α) : FSet α :=
  ⟨A.elems.filter p, A.nodup.filter p⟩

@[simp] theorem mem_filter {p : α → Bool} {x : α} {A : FSet α} :
    x ∈ filter p A ↔ x ∈ A ∧ p x = true := by
  simp [filter, mem_iff]

theorem filter_subset (p : α → Bool) (A : FSet α) : filter p A ⊆ A :=
  fun _ hx => (mem_filter.mp hx).1

/-- Erase a single element from a duplicate-free list. -/
def eraseList [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseList a xs

theorem mem_eraseList_of_nodup [DecidableEq α] {a x : α} {l : List α} (hn : l.Nodup) :
    x ∈ eraseList a l ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp [eraseList]
  | cons y ys ih =>
    rcases List.nodup_cons.mp hn with ⟨hy, hys⟩
    simp only [eraseList]
    split
    · rename_i heq
      subst heq
      constructor
      · intro hx
        exact ⟨List.mem_cons_of_mem y hx, fun hxy => hy (hxy ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne
        · exact hx'
    · rename_i hne
      simp only [List.mem_cons, ih hys]
      constructor
      · rintro (rfl | ⟨hx, hxa⟩)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr hx, hxa⟩
      · rintro ⟨rfl | hx, hxa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxa⟩

theorem nodup_eraseList [DecidableEq α] {a : α} {l : List α} (hn : l.Nodup) :
    (eraseList a l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    rcases List.nodup_cons.mp hn with ⟨hy, hys⟩
    simp only [eraseList]
    split
    · exact hys
    · refine List.nodup_cons.mpr ⟨?_, ih hys⟩
      intro hmem
      exact hy ((mem_eraseList_of_nodup hys).mp hmem).1

theorem length_eraseList_of_mem [DecidableEq α] {a : α} {l : List α} (hm : a ∈ l) :
    (eraseList a l).length + 1 = l.length := by
  induction l with
  | nil => cases hm
  | cons y ys ih =>
    simp only [eraseList]
    split
    · simp
    · rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd rfl hne
      · simp [ih hm']

/-- Core constructive injection lemma on duplicate-free lists. -/
theorem list_length_le_of_inj [DecidableEq β] (f : α → β) :
    ∀ {l1 : List α} {l2 : List β}, l1.Nodup → l2.Nodup →
      (∀ x ∈ l1, f x ∈ l2) →
      (∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) →
      l1.length ≤ l2.length
  | [], _, _, _, _, _ => Nat.zero_le _
  | a :: xs, l2, hn1, hn2, hmap, hinj => by
    rcases List.nodup_cons.mp hn1 with ⟨ha, hxs⟩
    have hfa : f a ∈ l2 := hmap a (List.mem_cons_self ..)
    have hlen : (eraseList (f a) l2).length + 1 = l2.length :=
      length_eraseList_of_mem hfa
    have hle : xs.length ≤ (eraseList (f a) l2).length := by
      refine list_length_le_of_inj f hxs (nodup_eraseList hn2) ?_ ?_
      · intro x hx
        have hfx : f x ∈ l2 := hmap x (List.mem_cons_of_mem a hx)
        have hne : f x ≠ f a := by
          intro heq
          have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq
          exact ha (hxa ▸ hx)
        exact (mem_eraseList_of_nodup hn2).mpr ⟨hfx, hne⟩
      · intro x hx y hy hxy
        exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    simp only [List.length_cons]
    omega

/-- Constructive Injection Cardinality Theorem for `FSet`. -/
theorem card_le_card_of_inj [DecidableEq β] {A : FSet α} {B : FSet β} (f : α → β)
    (hmap : ∀ x ∈ A, f x ∈ B)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.card ≤ B.card :=
  list_length_le_of_inj f A.nodup B.nodup hmap hinj

theorem card_le_card_of_subset [DecidableEq α] {A B : FSet α} (h : A ⊆ B) :
    A.card ≤ B.card :=
  card_le_card_of_inj id h (fun _ _ _ _ hxy => hxy)

theorem card_eq_card_of_equiv [DecidableEq α] {A B : FSet α} (h : ∀ x, x ∈ A ↔ x ∈ B) :
    A.card = B.card :=
  Nat.le_antisymm
    (card_le_card_of_subset (fun x hx => (h x).mp hx))
    (card_le_card_of_subset (fun x hx => (h x).mpr hx))

theorem card_eq_of_bij [DecidableEq α] [DecidableEq β] {A : FSet α} {B : FSet β}
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ A, f x ∈ B)
    (hg : ∀ y ∈ B, g y ∈ A)
    (hleft : ∀ x ∈ A, g (f x) = x)
    (hright : ∀ y ∈ B, f (g y) = y) :
    A.card = B.card := by
  apply Nat.le_antisymm
  · refine card_le_card_of_inj f hf ?_
    intro x hx y hy hxy
    have := congrArg g hxy
    rw [hleft x hx, hleft y hy] at this
    exact this
  · refine card_le_card_of_inj g hg ?_
    intro x hx y hy hxy
    have := congrArg f hxy
    rw [hright x hx, hright y hy] at this
    exact this

def union [DecidableEq α] (A B : FSet α) : FSet α :=
  ofList (A.elems ++ B.elems)

@[simp] theorem mem_union [DecidableEq α] {x : α} {A B : FSet α} :
    x ∈ union A B ↔ x ∈ A ∨ x ∈ B := by
  unfold union
  rw [mem_ofList, List.mem_append, mem_iff, mem_iff]

def inter [DecidableEq α] (A B : FSet α) : FSet α :=
  filter (fun x => decide (x ∈ B)) A

@[simp] theorem mem_inter [DecidableEq α] {x : α} {A B : FSet α} :
    x ∈ inter A B ↔ x ∈ A ∧ x ∈ B := by
  simp [inter]

def sdiff [DecidableEq α] (A B : FSet α) : FSet α :=
  filter (fun x => !decide (x ∈ B)) A

@[simp] theorem mem_sdiff [DecidableEq α] {x : α} {A B : FSet α} :
    x ∈ sdiff A B ↔ x ∈ A ∧ x ∉ B := by
  simp [sdiff]

theorem card_filter_add_card_filter_not (p : α → Bool) (A : FSet α) :
    (filter p A).card + (filter (fun x => !p x) A).card = A.card := by
  have h : ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases hx : p x <;> simp [List.filter, hx] <;> omega
  exact h A.elems

theorem card_inter_add_card_sdiff [DecidableEq α] (A B : FSet α) :
    (inter A B).card + (sdiff A B).card = A.card :=
  card_filter_add_card_filter_not (fun x => decide (x ∈ B)) A

theorem card_union_of_disjoint [DecidableEq α] {A B : FSet α}
    (hdisj : ∀ x, x ∈ A → x ∉ B) :
    (union A B).card = A.card + B.card := by
  have hnd : (A.elems ++ B.elems).Nodup := by
    refine List.nodup_append.mpr ⟨A.nodup, B.nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hdisj x hx hy
  have hEq : (union A B).card = (⟨A.elems ++ B.elems, hnd⟩ : FSet α).card := by
    apply card_eq_card_of_equiv
    intro x
    rw [mem_union]
    change x ∈ A ∨ x ∈ B ↔ x ∈ A.elems ++ B.elems
    simp [mem_iff, List.mem_append]
  rw [hEq]
  simp [card, List.length_append]

theorem card_union_eq_add_sdiff [DecidableEq α] (A B : FSet α) :
    (union A B).card = A.card + (sdiff B A).card := by
  have hEq : (union A B).card = (union A (sdiff B A)).card := by
    apply card_eq_card_of_equiv
    intro x
    simp only [mem_union, mem_sdiff]
    by_cases h : x ∈ A
    · simp [h]
    · simp [h]
  rw [hEq]
  apply card_union_of_disjoint
  intro x hx hxs
  exact (mem_sdiff.mp hxs).2 hx

theorem card_sdiff_add_card_of_subset [DecidableEq α] {A B : FSet α} (h : A ⊆ B) :
    (sdiff B A).card + A.card = B.card := by
  have hInt : (inter B A).card = A.card := by
    apply card_eq_card_of_equiv
    intro x
    simp only [mem_inter]
    constructor
    · exact fun hx => hx.2
    · exact fun hx => ⟨h x hx, hx⟩
  have := card_inter_add_card_sdiff B A
  omega

def image [DecidableEq β] (f : α → β) (A : FSet α) : FSet β :=
  ofList (A.elems.map f)

@[simp] theorem mem_image [DecidableEq β] {f : α → β} {y : β} {A : FSet α} :
    y ∈ image f A ↔ ∃ x ∈ A, f x = y := by
  unfold image
  rw [mem_ofList, List.mem_map]
  rfl

theorem card_image_of_inj [DecidableEq α] [DecidableEq β] {f : α → β} {A : FSet α}
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    (image f A).card = A.card := by
  have hnd : (A.elems.map f).Nodup := by
    have : ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a xs ih =>
        intro hnd hi
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        refine List.nodup_cons.mpr ⟨?_, ih hxs ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
          have hxa : x = a := hi x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
          exact ha (hxa ▸ hx)
        · intro x hx y hy hxy
          exact hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    exact this A.elems A.nodup hinj
  have hEq : (image f A).card = (⟨A.elems.map f, hnd⟩ : FSet β).card := by
    apply card_eq_card_of_equiv
    intro y
    rw [mem_image]
    change (∃ x ∈ A, f x = y) ↔ y ∈ A.elems.map f
    simp [mem_iff, List.mem_map]
  rw [hEq]
  simp [card, List.length_map]

/-- Cartesian product of two duplicate-free lists. -/
def listProduct (l1 : List α) (l2 : List β) : List (α × β) :=
  l1.flatMap (fun a => l2.map (fun b => (a, b)))

theorem mem_listProduct {l1 : List α} {l2 : List β} {p : α × β} :
    p ∈ listProduct l1 l2 ↔ p.1 ∈ l1 ∧ p.2 ∈ l2 := by
  rcases p with ⟨a, b⟩
  simp only [listProduct, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    cases h
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem nodup_listProduct {l1 : List α} {l2 : List β} (h1 : l1.Nodup) (h2 : l2.Nodup) :
    (listProduct l1 l2).Nodup := by
  induction l1 with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, hxs⟩
    simp only [listProduct, List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih hxs, ?_⟩
    · have : ∀ l : List β, l.Nodup → (l.map (fun b => (a, b))).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons b ys ihy =>
          intro hnd
          rcases List.nodup_cons.mp hnd with ⟨hb, hys⟩
          refine List.nodup_cons.mpr ⟨?_, ihy hys⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b', hb', heq⟩
          cases heq
          exact hb hb'
      exact this l2 h2
    · intro p hp q hq heq
      subst heq
      rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
      have hmem := mem_listProduct.mp hq
      exact ha hmem.1

theorem length_listProduct (l1 : List α) (l2 : List β) :
    (listProduct l1 l2).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp [listProduct]
  | cons a xs ih =>
    simp only [listProduct, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul]
    rw [← listProduct, ih]
    omega

def product (A : FSet α) (B : FSet β) : FSet (α × β) :=
  ⟨listProduct A.elems B.elems, nodup_listProduct A.nodup B.nodup⟩

@[simp] theorem mem_product {A : FSet α} {B : FSet β} {p : α × β} :
    p ∈ product A B ↔ p.1 ∈ A ∧ p.2 ∈ B :=
  mem_listProduct

@[simp] theorem card_product (A : FSet α) (B : FSet β) :
    (product A B).card = A.card * B.card :=
  length_listProduct A.elems B.elems

/-! ### Finite Sums (`Nat` and `Int`) -/

def listSum (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

@[simp] theorem listSum_nil (f : α → Nat) : listSum [] f = 0 := rfl

@[simp] theorem listSum_cons (a : α) (l : List α) (f : α → Nat) :
    listSum (a :: l) f = f a + listSum l f := rfl

theorem listSum_append (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem listSum_congr {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [listSum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_le_listSum {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [listSum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listSum_add (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [ih]; omega

theorem listSum_const (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp [ih, Nat.succ_mul]
    omega

theorem listSum_mul_left (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.mul_add]

theorem listSum_mul_right (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_mul]

theorem listSum_comm (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    listSum l1 (fun x => listSum l2 (fun y => f x y)) =
    listSum l2 (fun y => listSum l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    simp only [listSum_nil]
    induction l2 with
    | nil => rfl
    | cons b ys ihy => rw [listSum_cons, ← ihy, Nat.zero_add]
  | cons a xs ih =>
    simp only [listSum_cons]
    rw [ih, ← listSum_add]

theorem listSum_eraseList [DecidableEq α] {a : α} {l : List α} (hn : l.Nodup) (hm : a ∈ l) (f : α → Nat) :
    listSum l f = f a + listSum (eraseList a l) f := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    simp only [eraseList]
    split
    · rename_i heq; subst heq; rfl
    · rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd rfl hne
      · simp only [listSum_cons]
        rw [ih hxs hm']
        omega

theorem listSum_eq_of_perm [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      ∀ f : α → Nat, listSum l1 f = listSum l2 f
  | [], l2, _, _, hiff, f => by
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have := (hiff b).mpr (List.mem_cons_self ..)
      cases this
  | a :: xs, l2, hn1, hn2, hiff, f => by
    rcases List.nodup_cons.mp hn1 with ⟨ha, hxs⟩
    have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    rw [listSum_eraseList hn2 ha2 f]
    simp only [listSum_cons]
    congr 1
    apply listSum_eq_of_perm hxs (nodup_eraseList hn2)
    intro x
    rw [mem_eraseList_of_nodup hn2, ← hiff x]
    constructor
    · intro hx
      exact ⟨List.mem_cons_of_mem a hx, fun hxa => ha (hxa ▸ hx)⟩
    · rintro ⟨hx, hne⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd rfl hne
      · exact hx'

def sum (A : FSet α) (f : α → Nat) : Nat := listSum A.elems f

theorem sum_congr {A : FSet α} {f g : α → Nat} (h : ∀ x ∈ A, f x = g x) :
    A.sum f = A.sum g := listSum_congr h

theorem sum_le_sum {A : FSet α} {f g : α → Nat} (h : ∀ x ∈ A, f x ≤ g x) :
    A.sum f ≤ A.sum g := listSum_le_listSum h

theorem sum_add (A : FSet α) (f g : α → Nat) :
    A.sum (fun x => f x + g x) = A.sum f + A.sum g := listSum_add A.elems f g

theorem sum_const (A : FSet α) (c : Nat) :
    A.sum (fun _ => c) = A.card * c := listSum_const A.elems c

theorem sum_mul_left (A : FSet α) (c : Nat) (f : α → Nat) :
    A.sum (fun x => c * f x) = c * A.sum f := listSum_mul_left A.elems c f

theorem sum_mul_right (A : FSet α) (c : Nat) (f : α → Nat) :
    A.sum (fun x => f x * c) = A.sum f * c := listSum_mul_right A.elems c f

theorem sum_comm (A : FSet α) (B : FSet β) (f : α → β → Nat) :
    A.sum (fun x => B.sum (fun y => f x y)) = B.sum (fun y => A.sum (fun x => f x y)) :=
  listSum_comm A.elems B.elems f

theorem sum_eq_of_equiv [DecidableEq α] {A B : FSet α} (h : ∀ x, x ∈ A ↔ x ∈ B) (f : α → Nat) :
    A.sum f = B.sum f :=
  listSum_eq_of_perm A.nodup B.nodup h f

theorem sum_subset_of_zero_outside [DecidableEq α] {A B : FSet α} (hsub : A ⊆ B)
    (f : α → Nat) (hz : ∀ x ∈ B, x ∉ A → f x = 0) :
    A.sum f = B.sum f := by
  have h1 : B.sum f = A.sum f + (sdiff B A).sum f := by
    have hdisj : ∀ x, x ∈ A → x ∉ sdiff B A := fun x hx hxs => (mem_sdiff.mp hxs).2 hx
    have hnd : (A.elems ++ (sdiff B A).elems).Nodup := by
      refine List.nodup_append.mpr ⟨A.nodup, (sdiff B A).nodup, ?_⟩
      intro x hx y hy heq; subst heq; exact hdisj x hx hy
    have hEq : B.sum f = (⟨A.elems ++ (sdiff B A).elems, hnd⟩ : FSet α).sum f := by
      apply sum_eq_of_equiv
      intro x
      change x ∈ B ↔ x ∈ A.elems ++ (sdiff B A).elems
      rw [List.mem_append]
      change x ∈ B ↔ x ∈ A ∨ x ∈ sdiff B A
      rw [mem_sdiff]
      by_cases hxa : x ∈ A
      · simp [hxa, hsub x hxa]
      · simp [hxa]
    rw [hEq]
    exact listSum_append A.elems (sdiff B A).elems f
  have hzero : (sdiff B A).sum f = 0 := by
    have : (sdiff B A).sum f = (sdiff B A).sum (fun _ => 0) :=
      sum_congr (fun x hx => hz x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
    rw [this, sum_const]
    simp
  omega

theorem sum_eq_of_bij [DecidableEq α] [DecidableEq β] {A : FSet α} {B : FSet β}
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ A, f x ∈ B)
    (hg : ∀ y ∈ B, g y ∈ A)
    (hleft : ∀ x ∈ A, g (f x) = x)
    (hright : ∀ y ∈ B, f (g y) = y)
    (w : β → Nat) :
    A.sum (fun x => w (f x)) = B.sum w := by
  have hnd : (A.elems.map f).Nodup := by
    have : ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a xs ih =>
        intro hnd hi
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        refine List.nodup_cons.mpr ⟨?_, ih hxs ?_⟩
        · intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
          have := hi x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
          exact ha (this ▸ hx)
        · intro x hx y hy hxy
          exact hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    refine this A.elems A.nodup ?_
    intro x hx y hy hxy
    have := congrArg g hxy
    rw [hleft x hx, hleft y hy] at this
    exact this
  have hmapSum : ∀ l : List α, listSum l (fun x => w (f x)) = listSum (l.map f) w := by
    intro l
    induction l with
    | nil => rfl
    | cons a xs ih => simp [ih]
  rw [sum, hmapSum]
  refine listSum_eq_of_perm hnd B.nodup ?_ w
  intro y
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hf x hx
  · intro hy; exact ⟨g y, hg y hy, hright y hy⟩

theorem sum_ite_eq [DecidableEq α] (A : FSet α) (a : α) (c : Nat) :
    A.sum (fun x => if x = a then c else 0) = if a ∈ A then c else 0 := by
  have : ∀ l : List α, l.Nodup →
      listSum l (fun x => if x = a then c else 0) = if a ∈ l then c else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
      simp only [listSum_cons]
      rw [ih hxs]
      by_cases hxa : x = a
      · subst hxa
        simp [hx]
      · have hax : a ≠ x := fun h => hxa h.symm
        simp [hxa, hax]
  exact this A.elems A.nodup

theorem card_filter_eq_sum_ite (p : α → Bool) (A : FSet α) :
    (filter p A).card = A.sum (fun x => if p x then 1 else 0) := by
  have h : ∀ l : List α, (l.filter p).length = listSum l (fun x => if p x then 1 else 0) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases hx : p x <;> simp [List.filter, hx, ih] <;> omega
  exact h A.elems

/-- Exact fiber-decomposition cardinality identity. -/
theorem card_eq_sum_fiber [DecidableEq β] (A : FSet α) (B : FSet β) (f : α → β)
    (hmap : ∀ x ∈ A, f x ∈ B) :
    A.card = B.sum (fun b => (A.filter (fun a => decide (f a = b))).card) := by
  calc A.card
      = A.sum (fun _ => 1) := by rw [sum_const]; omega
    _ = A.sum (fun a => B.sum (fun b => if b = f a then 1 else 0)) := by
          apply sum_congr
          intro a ha
          rw [sum_ite_eq B (f a) 1]
          simp [hmap a ha]
    _ = B.sum (fun b => A.sum (fun a => if b = f a then 1 else 0)) := sum_comm A B _
    _ = B.sum (fun b => (A.filter (fun a => decide (f a = b))).card) := by
          apply sum_congr
          intro b _
          rw [card_filter_eq_sum_ite]
          apply sum_congr
          intro a _
          by_cases h : f a = b
          · simp [h]
          · have h' : b ≠ f a := fun heq => h heq.symm
            simp [h, h']

/-! ### Exact Discrete Cauchy-Schwarz & Weighted Cauchy-Schwarz (Pure Nat!) -/

/-- Elementary 2-term AM-GM in `Nat`: `2 * a * b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hsub : b = a + (b - a) := (Nat.add_sub_of_le h).symm
    have hmul : b * b = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
      conv => lhs; rw [hsub]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]
      omega
    have hprod : a * b = a * a + a * (b - a) := by
      conv => lhs; rw [hsub]
      rw [Nat.mul_add]
    omega
  · have h' : b ≤ a := Nat.le_of_not_le h
    have hsub : a = b + (a - b) := (Nat.add_sub_of_le h').symm
    have hmul : a * a = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
      conv => lhs; rw [hsub]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - b) b]
      omega
    have hprod : a * b = b * b + b * (a - b) := by
      conv => lhs; rw [hsub]
      rw [Nat.add_mul, Nat.mul_comm (a - b) b]
    omega

/-- Exact Discrete Cauchy-Schwarz over any `FSet` in pure `Nat` (no `Int` needed!). -/
theorem cauchy_schwarz_list (l : List α) (f g : α → Nat) :
    (listSum l (fun x => f x * g x)) * (listSum l (fun x => f x * g x)) ≤
    listSum l (fun x => f x * f x) * listSum l (fun x => g x * g x) := by
  have hdouble :
      2 * (listSum l (fun x => f x * g x) * listSum l (fun x => f x * g x)) ≤
      2 * (listSum l (fun x => f x * f x) * listSum l (fun x => g x * g x)) := by
    have hL :
        2 * (listSum l (fun x => f x * g x) * listSum l (fun x => f x * g x)) =
        listSum l (fun x => listSum l (fun y => 2 * ((f x * g y) * (f y * g x)))) := by
      have h1 : listSum l (fun x => f x * g x) * listSum l (fun y => f y * g y) =
          listSum l (fun x => listSum l (fun y => (f x * g y) * (f y * g x))) := by
        rw [← listSum_mul_right]
        apply listSum_congr
        intro x _
        rw [← listSum_mul_left]
        apply listSum_congr
        intro y _
        have : f x * g x * (f y * g y) = f x * g y * (f y * g x) := by
          ac_rfl
        exact this
      rw [h1, ← listSum_mul_left]
      apply listSum_congr
      intro x _
      rw [← listSum_mul_left]
    have hR :
        2 * (listSum l (fun x => f x * f x) * listSum l (fun x => g x * g x)) =
        listSum l (fun x => listSum l (fun y => (f x * g y) * (f x * g y) + (f y * g x) * (f y * g x))) := by
      have hA : listSum l (fun x => f x * f x) * listSum l (fun y => g y * g y) =
          listSum l (fun x => listSum l (fun y => (f x * g y) * (f x * g y))) := by
        rw [← listSum_mul_right]
        apply listSum_congr
        intro x _
        rw [← listSum_mul_left]
        apply listSum_congr
        intro y _
        ac_rfl
      have hB : listSum l (fun x => f x * f x) * listSum l (fun y => g y * g y) =
          listSum l (fun x => listSum l (fun y => (f y * g x) * (f y * g x))) := by
        rw [hA, listSum_comm]
      have h2 : 2 * (listSum l (fun x => f x * f x) * listSum l (fun y => g y * g y)) =
          listSum l (fun x => f x * f x) * listSum l (fun y => g y * g y) +
          listSum l (fun x => f x * f x) * listSum l (fun y => g y * g y) := by omega
      rw [h2]
      conv => lhs; arg 1; rw [hA]
      conv => lhs; arg 2; rw [hB]
      rw [← listSum_add]
      apply listSum_congr
      intro x _
      rw [← listSum_add]
    rw [hL, hR]
    apply listSum_le_listSum
    intro x _
    apply listSum_le_listSum
    intro y _
    exact two_mul_le_sq_add_sq (f x * g y) (f y * g x)
  omega

theorem cauchy_schwarz_nat (A : FSet α) (f g : α → Nat) :
    (A.sum (fun x => f x * g x)) ^ 2 ≤
    A.sum (fun x => f x ^ 2) * A.sum (fun x => g x ^ 2) := by
  have h := cauchy_schwarz_list A.elems f g
  have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
  simp only [sum, hsq]
  exact h

theorem cauchy_schwarz_const_one (A : FSet α) (f : α → Nat) :
    (A.sum f) ^ 2 ≤ A.card * A.sum (fun x => f x ^ 2) := by
  have h := cauchy_schwarz_nat A f (fun _ => 1)
  have h1 : A.sum (fun x => f x * 1) = A.sum f := sum_congr (fun _ _ => Nat.mul_one _)
  have h2 : A.sum (fun _ => (1 : Nat) ^ 2) = A.card := by
    simpa using sum_const A 1
  rw [h1, h2, Nat.mul_comm] at h
  exact h

/-- Weighted Cauchy-Schwarz in pure `Nat` (ZERO square roots!):
    `(∑ w x * f x)^2 ≤ (∑ w x) * (∑ w x * f x ^ 2)`. -/
theorem weighted_cauchy_schwarz_list (l : List α) (w f : α → Nat) :
    (listSum l (fun x => w x * f x)) * (listSum l (fun x => w x * f x)) ≤
    listSum l w * listSum l (fun x => w x * (f x * f x)) := by
  have hdouble :
      2 * (listSum l (fun x => w x * f x) * listSum l (fun x => w x * f x)) ≤
      2 * (listSum l w * listSum l (fun x => w x * (f x * f x))) := by
    have hL :
        2 * (listSum l (fun x => w x * f x) * listSum l (fun x => w x * f x)) =
        listSum l (fun x => listSum l (fun y => w x * w y * (2 * (f x * f y)))) := by
      have h1 : listSum l (fun x => w x * f x) * listSum l (fun y => w y * f y) =
          listSum l (fun x => listSum l (fun y => w x * w y * (f x * f y))) := by
        rw [← listSum_mul_right]
        apply listSum_congr
        intro x _
        rw [← listSum_mul_left]
        apply listSum_congr
        intro y _
        ac_rfl
      rw [h1, ← listSum_mul_left]
      apply listSum_congr
      intro x _
      rw [← listSum_mul_left]
      apply listSum_congr
      intro y _
      ac_rfl
    have hR :
        2 * (listSum l w * listSum l (fun x => w x * (f x * f x))) =
        listSum l (fun x => listSum l (fun y => w x * w y * (f x * f x + f y * f y))) := by
      have hA : listSum l w * listSum l (fun y => w y * (f y * f y)) =
          listSum l (fun x => listSum l (fun y => w x * w y * (f y * f y))) := by
        rw [← listSum_mul_right]
        apply listSum_congr
        intro x _
        rw [← listSum_mul_left]
        apply listSum_congr
        intro y _
        ac_rfl
      have hB : listSum l w * listSum l (fun y => w y * (f y * f y)) =
          listSum l (fun x => listSum l (fun y => w x * w y * (f x * f x))) := by
        rw [hA, listSum_comm]
        apply listSum_congr
        intro x _
        apply listSum_congr
        intro y _
        ac_rfl
      have h2 : 2 * (listSum l w * listSum l (fun y => w y * (f y * f y))) =
          listSum l w * listSum l (fun y => w y * (f y * f y)) +
          listSum l w * listSum l (fun y => w y * (f y * f y)) := by omega
      rw [h2]
      conv => lhs; arg 1; rw [hB]
      conv => lhs; arg 2; rw [hA]
      rw [← listSum_add]
      apply listSum_congr
      intro x _
      rw [← listSum_add]
      apply listSum_congr
      intro y _
      rw [Nat.mul_add]
    rw [hL, hR]
    apply listSum_le_listSum
    intro x _
    apply listSum_le_listSum
    intro y _
    exact Nat.mul_le_mul_left (w x * w y) (two_mul_le_sq_add_sq (f x) (f y))
  omega

theorem weighted_cauchy_schwarz_nat (A : FSet α) (w f : α → Nat) :
    (A.sum (fun x => w x * f x)) ^ 2 ≤
    A.sum w * A.sum (fun x => w x * f x ^ 2) := by
  have h := weighted_cauchy_schwarz_list A.elems w f
  have hsq : ∀ n : Nat, n ^ 2 = n * n := fun n => by simp [Nat.pow_succ]
  simp only [sum, hsq]
  exact h

/-! ### Constructive Powerset and Minimal-Ratio Subset Selection (ZERO Classical.choice!) -/

/-- All sublists of a list. -/
def sublists : List α → List (List α)
  | [] => [[]]
  | a :: xs =>
    let rest := sublists xs
    rest ++ rest.map (fun l => a :: l)

theorem nodup_of_mem_sublists {l s : List α} (hnd : l.Nodup) (hs : s ∈ sublists l) :
    s.Nodup ∧ (∀ x ∈ s, x ∈ l) := by
  induction l generalizing s with
  | nil =>
    simp only [sublists, List.mem_singleton] at hs
    subst hs
    exact ⟨List.nodup_nil, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
    simp only [sublists, List.mem_append, List.mem_map] at hs
    rcases hs with hs' | ⟨t, ht, rfl⟩
    · rcases ih hxs hs' with ⟨htnd, htsub⟩
      exact ⟨htnd, fun x hx => List.mem_cons_of_mem a (htsub x hx)⟩
    · rcases ih hxs ht with ⟨htnd, htsub⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hat => ha (htsub a hat), htnd⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (htsub x hx')

theorem exists_sublist_equiv [DecidableEq α] {l : List α} :
    ∀ {Y : List α}, (∀ x ∈ Y, x ∈ l) →
      ∃ s ∈ sublists l, ∀ x, x ∈ s ↔ x ∈ Y := by
  induction l with
  | nil =>
    intro Y hsub
    refine ⟨[], by simp [sublists], fun x => ?_⟩
    simp only [List.not_mem_nil, false_iff]
    intro hx
    exact List.not_mem_nil (hsub x hx)
  | cons a xs ih =>
    intro Y hsub
    let Y' := Y.filter (fun x => decide (x ≠ a))
    have hsub' : ∀ x ∈ Y', x ∈ xs := by
      intro x hx
      simp only [Y', List.mem_filter, decide_eq_true_eq] at hx
      rcases List.mem_cons.mp (hsub x hx.1) with rfl | hxs
      · exact absurd rfl hx.2
      · exact hxs
    rcases ih hsub' with ⟨s, hs, hiff⟩
    by_cases ha : a ∈ Y
    · refine ⟨a :: s, ?_, ?_⟩
      · simp only [sublists, List.mem_append, List.mem_map]
        exact Or.inr ⟨s, hs, rfl⟩
      · intro x
        simp only [List.mem_cons, hiff x, Y', List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨hx, _⟩)
          · exact ha
          · exact hx
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hx, hxa⟩
    · refine ⟨s, ?_, ?_⟩
      · simp only [sublists, List.mem_append]
        exact Or.inl hs
      · intro x
        simp only [hiff x, Y', List.mem_filter, decide_eq_true_eq]
        constructor
        · exact fun hx => hx.1
        · intro hx
          exact ⟨hx, fun hxa => ha (hxa ▸ hx)⟩

/-- Total transitive preorder on positive-cardinality sets: `w X / |X| ≤ w Y / |Y|`. -/
def ratioLe (w : FSet α → Nat) (X Y : FSet α) : Bool :=
  decide (w X * Y.card ≤ w Y * X.card)

theorem ratioLe_trans {w : FSet α → Nat} {X Y Z : FSet α}
    (hY : Y.card > 0)
    (h1 : w X * Y.card ≤ w Y * X.card)
    (h2 : w Y * Z.card ≤ w Z * Y.card) :
    w X * Z.card ≤ w Z * X.card := by
  have hmul : w X * Z.card * Y.card ≤ w Z * X.card * Y.card := by
    calc w X * Z.card * Y.card
        = (w X * Y.card) * Z.card := by ac_rfl
      _ ≤ (w Y * X.card) * Z.card := Nat.mul_le_mul_right Z.card h1
      _ = (w Y * Z.card) * X.card := by ac_rfl
      _ ≤ (w Z * Y.card) * X.card := Nat.mul_le_mul_right X.card h2
      _ = w Z * X.card * Y.card := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hY

/-- Constructive minimum over a nonempty list of positive-cardinality `FSet`s. -/
def pickMinRatio (w : FSet α → Nat) : FSet α → List (FSet α) → FSet α
  | best, [] => best
  | best, y :: ys =>
    if w y * best.card ≤ w best * y.card then
      pickMinRatio w y ys
    else
      pickMinRatio w best ys

theorem pickMinRatio_spec (w : FSet α → Nat) :
    ∀ (best : FSet α) (rest : List (FSet α)),
      best.card > 0 →
      (∀ Y ∈ rest, Y.card > 0) →
      let M := pickMinRatio w best rest
      (M = best ∨ M ∈ rest) ∧
      M.card > 0 ∧
      w M * best.card ≤ w best * M.card ∧
      ∀ Y ∈ rest, w M * Y.card ≤ w Y * M.card
  | best, [], hbest, _ => ⟨Or.inl rfl, hbest, Nat.le_refl _, fun _ h => by cases h⟩
  | best, y :: ys, hbest, hrest => by
    have hy : y.card > 0 := hrest y (List.mem_cons_self ..)
    have hys : ∀ Z ∈ ys, Z.card > 0 := fun Z hZ => hrest Z (List.mem_cons_of_mem y hZ)
    simp only [pickMinRatio]
    split
    · rename_i hle
      have ih := pickMinRatio_spec w y ys hy hys
      rcases ih with ⟨hmem, hMpos, hMy, hMys⟩
      refine ⟨?_, hMpos, ratioLe_trans hy hMy hle, ?_⟩
      · rcases hmem with hEq | hm
        · refine Or.inr ?_
          rw [hEq]
          exact List.mem_cons_self ..
        · exact Or.inr (List.mem_cons_of_mem y hm)
      · intro Z hZ
        rcases List.mem_cons.mp hZ with rfl | hZ'
        · exact hMy
        · exact hMys Z hZ'
    · rename_i hgt
      have hle : w best * y.card ≤ w y * best.card := Nat.le_of_lt (Nat.lt_of_not_le hgt)
      have ih := pickMinRatio_spec w best ys hbest hys
      rcases ih with ⟨hmem, hMpos, hMbest, hMys⟩
      refine ⟨?_, hMpos, hMbest, ?_⟩
      · rcases hmem with hEq | hm
        · exact Or.inl hEq
        · exact Or.inr (List.mem_cons_of_mem y hm)
      · intro Z hZ
        rcases List.mem_cons.mp hZ with rfl | hZ'
        · exact ratioLe_trans hbest hMbest hle
        · exact hMys Z hZ'

/-- Constructive existence of a nonempty subset `X ⊆ A` minimizing `w(X) / |X|`
    over all nonempty subsets `Y ⊆ A`, assuming `w` is extensional (`w Y1 = w Y2`
    when `Y1` and `Y2` have the same elements). ZERO `Classical.choice`! -/
theorem exists_min_ratio_nonempty_subset [DecidableEq α] (A : FSet α) (hA : A.card > 0)
    (w : FSet α → Nat)
    (hw_ext : ∀ Y1 Y2 : FSet α, (∀ x, x ∈ Y1 ↔ x ∈ Y2) → w Y1 = w Y2) :
    ∃ X : FSet α, X ⊆ A ∧ X.card > 0 ∧
      ∀ Y : FSet α, Y ⊆ A → Y.card > 0 → w X * Y.card ≤ w Y * X.card := by
  let raw : List (FSet α) :=
    (sublists A.elems).attach.filterMap (fun ⟨s, hs⟩ =>
      if hpos : s.length > 0 then
        some ⟨s, (nodup_of_mem_sublists A.nodup hs).1⟩
      else none)
  have hraw_sub : ∀ Z ∈ raw, Z ⊆ A ∧ Z.card > 0 := by
    intro Z hZ
    simp only [raw, List.mem_filterMap, List.mem_attach, true_and] at hZ
    rcases hZ with ⟨⟨s, hs⟩, hsome⟩
    split at hsome
    · rename_i hpos
      cases hsome
      exact ⟨(nodup_of_mem_sublists A.nodup hs).2, hpos⟩
    · cases hsome
  have hspec := pickMinRatio_spec w A raw hA (fun Z hZ => (hraw_sub Z hZ).2)
  rcases hspec with ⟨hMmem, hMpos, _, hMmin⟩
  let M := pickMinRatio w A raw
  have hMsub : M ⊆ A := by
    rcases hMmem with hEq | hIn
    · change pickMinRatio w A raw ⊆ A
      rw [hEq]; exact subset_refl A
    · exact (hraw_sub M hIn).1
  refine ⟨M, hMsub, hMpos, ?_⟩
  intro Y hYsub hYpos
  rcases exists_sublist_equiv (l := A.elems) (Y := Y.elems) hYsub with ⟨s, hs, hiff⟩
  let S : FSet α := ⟨s, (nodup_of_mem_sublists A.nodup hs).1⟩
  have hcardEq : S.card = Y.card := card_eq_card_of_equiv hiff
  have hSpos : s.length > 0 := by
    change S.card > 0
    omega
  have hSin : S ∈ raw := by
    simp only [raw, List.mem_filterMap, List.mem_attach, true_and]
    exact ⟨⟨s, hs⟩, by simp [hSpos, S]⟩
  have hMleS : w M * S.card ≤ w S * M.card := hMmin S hSin
  have hwEq : w S = w Y := hw_ext S Y hiff
  rw [hcardEq, hwEq] at hMleS
  exact hMleS

end FSet
end AddComb
