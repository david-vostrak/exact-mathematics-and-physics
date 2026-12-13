-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# Algebraic Foundations (Init-Only, Choice-Free)

Constructive definitions of `CommRing`, `Field`, `FiniteField`, prime fields `ZMod p`,
combinatorial identities (`choose`, `fact`, hockey-stick, trinomial identity),
and `Fin`/`List` finite sums and products with zero external dependencies and zero `Classical.choice`.
-/

namespace PolyMethod

/-! ## 1. Commutative Rings and Fields -/

class CommRing (α : Type u) extends Zero α, One α, Add α, Mul α, Neg α where
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_comm : ∀ a b : α, a + b = b + a
  add_neg_cancel : ∀ a : α, a + (-a) = 0
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  mul_comm : ∀ a b : α, a * b = b * a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c

instance [CommRing α] : Sub α where
  sub a b := a + (-b)

def nsmul [CommRing α] : Nat → α → α
  | 0, _ => 0
  | n + 1, a => nsmul n a + a

def natCast [CommRing α] (n : Nat) : α := nsmul n (1 : α)

def npow [CommRing α] : α → Nat → α
  | _, 0 => 1
  | a, n + 1 => npow a n * a

instance [CommRing α] : Pow α Nat where
  pow := npow

namespace CommRing

variable {α : Type u} [CommRing α]

theorem add_zero (a : α) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : α) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : α) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : α) : a - b = a + (-b) := rfl

theorem add_left_cancel {a b c : α} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : α} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : α} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel]

theorem neg_zero : -(0 : α) = 0 := by
  symm
  exact neg_unique (zero_add 0)

theorem neg_neg (a : α) : -(-a) = a := by
  symm
  exact neg_unique (neg_add_cancel a)

theorem neg_add (a b : α) : -(a + b) = (-a) + (-b) := by
  symm
  apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
    _ = 0 := zero_add 0

theorem sub_self (a : α) : a - a = 0 := add_neg_cancel a

theorem sub_zero (a : α) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : α) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem add_sub_cancel (a b : α) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : α) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem sub_eq_zero {a b : α} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    rw [sub_add_cancel, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem mul_zero (a : α) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by
  apply neg_unique
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_mul (a : α) : (-1) * a = -a := by
  rw [neg_mul, one_mul]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem nsmul_zero (a : α) : nsmul 0 a = 0 := rfl
theorem nsmul_succ (n : Nat) (a : α) : nsmul (n + 1) a = nsmul n a + a := rfl

theorem nsmul_one (a : α) : nsmul 1 a = a := by
  rw [nsmul_succ, nsmul_zero, zero_add]

theorem nsmul_zero_right (n : Nat) : nsmul n (0 : α) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmul_succ, ih, add_zero]

theorem nsmul_add (m n : Nat) (a : α) : nsmul (m + n) a = nsmul m a + nsmul n a := by
  induction n with
  | zero => rw [Nat.add_zero, nsmul_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, nsmul_succ, ih, nsmul_succ, add_assoc]

theorem nsmul_add_right (n : Nat) (a b : α) : nsmul n (a + b) = nsmul n a + nsmul n b := by
  induction n with
  | zero => rw [nsmul_zero, nsmul_zero, nsmul_zero, add_zero]
  | succ n ih =>
    rw [nsmul_succ, nsmul_succ, nsmul_succ, ih]
    calc (nsmul n a + nsmul n b) + (a + b)
        = nsmul n a + (nsmul n b + a) + b := by rw [add_assoc, add_assoc, ← add_assoc (nsmul n b) a b, ← add_assoc]
      _ = nsmul n a + (a + nsmul n b) + b := by rw [add_comm (nsmul n b) a]
      _ = (nsmul n a + a) + (nsmul n b + b) := by rw [add_assoc, add_assoc, ← add_assoc (nsmul n a) a]

theorem nsmul_mul_left (n : Nat) (a b : α) : nsmul n a * b = nsmul n (a * b) := by
  induction n with
  | zero => rw [nsmul_zero, nsmul_zero, zero_mul]
  | succ n ih => rw [nsmul_succ, nsmul_succ, right_distrib, ih]

theorem nsmul_mul_right (n : Nat) (a b : α) : a * nsmul n b = nsmul n (a * b) := by
  rw [mul_comm, nsmul_mul_left, mul_comm]

theorem nsmul_mul (m n : Nat) (a : α) : nsmul (m * n) a = nsmul m (nsmul n a) := by
  induction m with
  | zero => rw [Nat.zero_mul, nsmul_zero, nsmul_zero]
  | succ m ih => rw [Nat.succ_mul, nsmul_add, ih, nsmul_succ]

theorem nsmul_eq_natCast_mul (n : Nat) (a : α) : nsmul n a = natCast n * a := by
  rw [natCast, nsmul_mul_left, one_mul]

theorem natCast_zero : (natCast 0 : α) = 0 := rfl
theorem natCast_one : (natCast 1 : α) = 1 := nsmul_one 1

theorem natCast_add (m n : Nat) : (natCast (m + n) : α) = natCast m + natCast n :=
  nsmul_add m n 1

theorem natCast_mul (m n : Nat) : (natCast (m * n) : α) = natCast m * natCast n := by
  rw [natCast, nsmul_mul, nsmul_eq_natCast_mul, natCast]
  rfl

theorem npow_zero (a : α) : a ^ 0 = 1 := rfl
theorem npow_succ (a : α) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem npow_one (a : α) : a ^ 1 = a := by
  rw [npow_succ, npow_zero, one_mul]

theorem one_npow (n : Nat) : (1 : α) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow_succ, ih, mul_one]

theorem zero_npow {n : Nat} (hn : n ≠ 0) : (0 : α) ^ n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => rw [npow_succ, mul_zero]

theorem npow_add (a : α) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, npow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, npow_succ, ih, npow_succ, mul_assoc]

theorem mul_npow (a b : α) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [npow_zero, npow_zero, npow_zero, mul_one]
  | succ n ih =>
    rw [npow_succ, npow_succ, npow_succ, ih]
    calc (a ^ n * b ^ n) * (a * b)
        = a ^ n * (b ^ n * a) * b := by rw [mul_assoc, mul_assoc, ← mul_assoc (b ^ n) a b, ← mul_assoc]
      _ = a ^ n * (a * b ^ n) * b := by rw [mul_comm (b ^ n) a]
      _ = (a ^ n * a) * (b ^ n * b) := by rw [mul_assoc, mul_assoc, ← mul_assoc (a ^ n) a]

end CommRing

class Field (α : Type u) extends CommRing α where
  inv : α → α
  zero_ne_one : (0 : α) ≠ 1
  mul_inv_cancel : ∀ a : α, a ≠ 0 → a * inv a = 1
  inv_zero : inv 0 = 0

namespace Field

variable {α : Type u} [Field α]

theorem inv_mul_cancel {a : α} (ha : a ≠ 0) : Field.inv a * a = 1 := by
  rw [CommRing.mul_comm, Field.mul_inv_cancel a ha]

end Field

section FieldDec

variable {α : Type u} [Field α] [DecidableEq α]

theorem field_mul_eq_zero {a b : α} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  if ha : a = 0 then
    exact Or.inl ha
  else
    right
    have h1 := congrArg (Field.inv a * ·) h
    rw [← CommRing.mul_assoc, Field.inv_mul_cancel ha, CommRing.one_mul, CommRing.mul_zero] at h1
    exact h1

theorem field_mul_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases field_mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

omit [DecidableEq α] in
theorem field_mul_left_cancel {a b c : α} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (Field.inv a * ·) h
  rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, Field.inv_mul_cancel ha,
      CommRing.one_mul, CommRing.one_mul] at h1
  exact h1

omit [DecidableEq α] in
theorem field_mul_right_cancel {a b c : α} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c] at h
  exact field_mul_left_cancel hc h

omit [DecidableEq α] in
theorem field_inv_ne_zero {a : α} (ha : a ≠ 0) : Field.inv a ≠ 0 := by
  intro h
  have h1 := Field.mul_inv_cancel a ha
  rw [h, CommRing.mul_zero] at h1
  exact Field.zero_ne_one h1

theorem field_npow_ne_zero {a : α} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero =>
    rw [CommRing.npow_zero]
    exact fun h => Field.zero_ne_one h.symm
  | succ n ih =>
    rw [CommRing.npow_succ]
    exact field_mul_ne_zero ih ha

end FieldDec

/-! ## 2. List Utilities, Finite Sums/Products, and `Fin` Indexing -/

def listSum [CommRing α] : List α → α
  | [] => 0
  | x :: xs => x + listSum xs

def listProd [CommRing α] : List α → α
  | [] => 1
  | x :: xs => x * listProd xs

section ListAlg

variable {α : Type u} [CommRing α]

theorem listSum_nil : listSum ([] : List α) = 0 := rfl
theorem listSum_cons (x : α) (xs : List α) : listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (xs ys : List α) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum, CommRing.zero_add]
  | cons x xs ih => simp [listSum, ih, CommRing.add_assoc]

theorem listSum_zero_of_all {l : List β} {f : β → α} (h : ∀ x ∈ l, f x = 0) :
    listSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [listSum, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy)), CommRing.zero_add]

theorem listSum_map_add {l : List β} (f g : β → α) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum, CommRing.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    calc (f x + g x) + (listSum (xs.map f) + listSum (xs.map g))
        = f x + (g x + listSum (xs.map f)) + listSum (xs.map g) := by
            rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (g x), ← CommRing.add_assoc]
      _ = f x + (listSum (xs.map f) + g x) + listSum (xs.map g) := by
            rw [CommRing.add_comm (g x)]
      _ = (f x + listSum (xs.map f)) + (g x + listSum (xs.map g)) := by
            rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (f x)]

theorem listSum_map_mul_left {l : List β} (c : α) (f : β → α) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum, CommRing.mul_zero]
  | cons x xs ih => simp [listSum, ih, CommRing.left_distrib]

theorem listSum_map_mul_right {l : List β} (f : β → α) (c : α) :
    listSum (l.map (fun x => f x * c)) = listSum (l.map f) * c := by
  induction l with
  | nil => simp [listSum, CommRing.zero_mul]
  | cons x xs ih => simp [listSum, ih, CommRing.right_distrib]

theorem listSum_map_congr {l : List β} {f g : β → α} (h : ∀ x ∈ l, f x = g x) :
    listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [listSum, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_map_swap {l1 : List β} {l2 : List γ} (f : β → γ → α) :
    listSum (l1.map (fun x => listSum (l2.map (fun y => f x y)))) =
    listSum (l2.map (fun y => listSum (l1.map (fun x => f x y)))) := by
  induction l1 with
  | nil =>
    simp [listSum]
    symm
    exact listSum_zero_of_all (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [← listSum_map_add]

theorem listSum_flatMap {l : List β} (g : β → List γ) (f : γ → α) :
    listSum ((l.flatMap g).map f) = listSum (l.map (fun x => listSum ((g x).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.map_append, listSum_append, listSum_cons, ih]

theorem listSum_map_single [DecidableEq β] {l : List β} (hl : l.Nodup) {a : β} (ha : a ∈ l)
    (f : β → α) (hf : ∀ x ∈ l, x ≠ a → f x = 0) :
    listSum (l.map f) = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hx_notin, hxs⟩ := List.nodup_cons.mp hl
    cases ha with
    | head =>
      rw [List.map_cons, listSum_cons]
      have hz : listSum (xs.map f) = 0 := listSum_zero_of_all fun y hy =>
        hf y (List.Mem.tail _ hy) (fun h => hx_notin (h ▸ hy))
      rw [hz, CommRing.add_zero]
    | tail _ hmem =>
      rw [List.map_cons, listSum_cons]
      have hne : x ≠ a := fun h => hx_notin (h ▸ hmem)
      rw [hf x (List.Mem.head _) hne, CommRing.zero_add]
      exact ih hxs hmem (fun y hy => hf y (List.Mem.tail _ hy))

theorem listProd_nil : listProd ([] : List α) = 1 := rfl
theorem listProd_cons (x : α) (xs : List α) : listProd (x :: xs) = x * listProd xs := rfl

theorem listProd_append (xs ys : List α) : listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd, CommRing.one_mul]
  | cons x xs ih => simp [listProd, ih, CommRing.mul_assoc]

theorem listProd_map_congr {l : List β} {f g : β → α} (h : ∀ x ∈ l, f x = g x) :
    listProd (l.map f) = listProd (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [listProd, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listProd_eq_zero_of_mem {l : List α} (h : (0 : α) ∈ l) : listProd l = 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => rw [listProd_cons, CommRing.zero_mul]
    | tail _ hm => rw [listProd_cons, ih hm, CommRing.mul_zero]

theorem listProd_map_mul {l : List β} (f g : β → α) :
    listProd (l.map (fun x => f x * g x)) = listProd (l.map f) * listProd (l.map g) := by
  induction l with
  | nil => simp [listProd, CommRing.mul_one]
  | cons x xs ih =>
    simp only [List.map_cons, listProd_cons, ih]
    calc (f x * g x) * (listProd (xs.map f) * listProd (xs.map g))
        = f x * (g x * listProd (xs.map f)) * listProd (xs.map g) := by
            rw [CommRing.mul_assoc, CommRing.mul_assoc, ← CommRing.mul_assoc (g x), ← CommRing.mul_assoc]
      _ = f x * (listProd (xs.map f) * g x) * listProd (xs.map g) := by
            rw [CommRing.mul_comm (g x)]
      _ = (f x * listProd (xs.map f)) * (g x * listProd (xs.map g)) := by
            rw [CommRing.mul_assoc, CommRing.mul_assoc, ← CommRing.mul_assoc (f x)]

end ListAlg

/-! ### Constructive Deduplication and Subset Cardinality -/

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedup [DecidableEq α] {x : α} {l : List α} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a xs ih =>
    simp only [dedup]
    split
    · rename_i h
      rw [ih]
      constructor
      · intro hx; exact List.Mem.tail _ hx
      · intro hx
        cases hx with
        | head => exact ih.mp h
        | tail _ h' => exact h'
    · simp [ih]

theorem dedup_nodup [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

def removeOne [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: removeOne x ys

theorem length_removeOne_of_mem [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    (removeOne x l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [removeOne]
    if hyx : y = x then
      simp [hyx]
    else
      simp only [hyx, ↓reduceIte, List.length_cons]
      cases h with
      | head => exact absurd rfl hyx
      | tail _ hmem =>
        have := ih hmem
        exact congrArg (· + 1) this

theorem mem_removeOne_of_ne [DecidableEq α] {x y : α} {l : List α} (hne : y ≠ x) (h : y ∈ l) :
    y ∈ removeOne x l := by
  induction l with
  | nil => cases h
  | cons z zs ih =>
    simp only [removeOne]
    if hzx : z = x then
      simp only [hzx, ↓reduceIte]
      cases h with
      | head => exact absurd hzx hne
      | tail _ hmem => exact hmem
    else
      simp only [hzx, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem length_le_of_subset_nodup [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have ⟨hx_notin, hxs⟩ := List.nodup_cons.mp hnd
    have hx_in : x ∈ l2 := hsub x (List.Mem.head _)
    have hlen : (removeOne x l2).length + 1 = l2.length :=
      length_removeOne_of_mem hx_in
    have hsub' : ∀ y ∈ xs, y ∈ removeOne x l2 := by
      intro y hy
      have hne : y ≠ x := fun h => hx_notin (h ▸ hy)
      exact mem_removeOne_of_ne hne (hsub y (List.Mem.tail _ hy))
    have hle := ih hxs hsub'
    rw [List.length_cons, ← hlen]
    exact Nat.add_le_add_right hle 1

theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb heq
    have hlt : a < n := List.mem_range.mp ha
    have hbn : b = n := List.mem_singleton.mp hb
    rw [heq, hbn] at hlt
    exact Nat.lt_irrefl n hlt

theorem nodup_sublist_of_take {l : List α} (hnd : l.Nodup) (k : Nat) : (l.take k).Nodup :=
  hnd.sublist (List.take_sublist k l)

theorem exists_of_not_forall_mem {l : List α} {P : α → Prop} [DecidablePred P]
    (h : ¬ ∀ x ∈ l, P x) : ∃ x ∈ l, ¬ P x := by
  induction l with
  | nil =>
    exfalso
    apply h
    intro x hx; cases hx
  | cons a xs ih =>
    if ha : P a then
      have h' : ¬ ∀ x ∈ xs, P x := by
        intro hxs
        apply h
        intro x hx
        cases hx with
        | head => exact ha
        | tail _ hmem => exact hxs x hmem
      obtain ⟨y, hy, hny⟩ := ih h'
      exact ⟨y, List.Mem.tail _ hy, hny⟩
    else
      exact ⟨a, List.Mem.head _, ha⟩

/-! ### `Fin` Enumeration, Splitting, Sums, and Products -/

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

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [finList, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj
    · exact ih.map Fin.succ (fun _ _ hne h => hne (Fin.succ_inj.mp h))

abbrev finCons {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a f

abbrev finTail {n : Nat} (f : Fin (n + 1) → α) : Fin n → α :=
  fun i => f i.succ

def finSuccAbove {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem finSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    finSuccAbove p j ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSuccAbove] at hv
  split at hv <;> (simp only at hv; omega)

theorem finSuccAbove_inj {n : Nat} (p : Fin (n + 1)) {j1 j2 : Fin n}
    (h : finSuccAbove p j1 = finSuccAbove p j2) : j1 = j2 := by
  have hv := congrArg Fin.val h
  simp only [finSuccAbove] at hv
  split at hv <;> split at hv <;> (simp only at hv; apply Fin.ext; omega)

@[simp] theorem finCons_zero {n : Nat} (a : α) (f : Fin n → α) :
    finCons a f 0 = a := rfl

@[simp] theorem finCons_succ {n : Nat} (a : α) (f : Fin n → α) (i : Fin n) :
    finCons a f i.succ = f i := rfl

@[simp] theorem finTail_finCons {n : Nat} (a : α) (f : Fin n → α) :
    finTail (finCons a f) = f := rfl

theorem finCons_eta {n : Nat} (f : Fin (n + 1) → α) :
    finCons (f 0) (finTail f) = f := by
  funext i
  cases i using Fin.cases <;> rfl

theorem fin_fun_ext_cons {n : Nat} {f g : Fin (n + 1) → α}
    (h0 : f 0 = g 0) (ht : finTail f = finTail g) : f = g := by
  rw [← finCons_eta f, ← finCons_eta g, h0, ht]

def decEqFinFun {α : Type u} [DecidableEq α] : {n : Nat} → (f g : Fin n → α) → Decidable (f = g)
  | 0, _, _ => isTrue (funext (fun i => Fin.elim0 i))
  | _ + 1, f, g =>
    match decEq (f 0) (g 0), decEqFinFun (finTail f) (finTail g) with
    | isTrue h0, isTrue ht => isTrue (fin_fun_ext_cons h0 ht)
    | isFalse h0, _ => isFalse (fun h => h0 (congrFun h 0))
    | _, isFalse ht => isFalse (fun h => ht (congrArg finTail h))

instance instDecidableEqFinFun {α : Type u} [DecidableEq α] {n : Nat} : DecidableEq (Fin n → α) :=
  decEqFinFun

def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinNat (finTail f)

def prodFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFinNat (finTail f)

@[simp] theorem sumFinNat_zero (f : Fin 0 → Nat) : sumFinNat f = 0 := rfl
@[simp] theorem sumFinNat_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFinNat f = f 0 + sumFinNat (finTail f) := rfl

@[simp] theorem prodFinNat_zero (f : Fin 0 → Nat) : prodFinNat f = 1 := rfl
@[simp] theorem prodFinNat_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    prodFinNat f = f 0 * prodFinNat (finTail f) := rfl

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat_succ]
    rw [ih (finTail f) (finTail g)]
    omega

theorem le_sumFinNat {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ sumFinNat f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [sumFinNat_succ]
    | succ j =>
      have hle : f j.succ ≤ sumFinNat (finTail f) := ih (finTail f) j
      simp only [sumFinNat_succ]
      omega

theorem sumFinNat_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    sumFinNat f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [sumFinNat_succ]
    constructor
    · intro h i
      cases i using Fin.cases with
      | zero => omega
      | succ j => exact (ih (finTail f)).mp (by omega) j
    · intro h
      have h0 : f 0 = 0 := h 0
      have ht : sumFinNat (finTail f) = 0 := (ih (finTail f)).mpr (fun j => h j.succ)
      omega

theorem prodFinNat_mul {n : Nat} (f g : Fin n → Nat) :
    prodFinNat (fun i => f i * g i) = prodFinNat f * prodFinNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFinNat_succ]
    rw [ih (finTail f) (finTail g)]
    ac_rfl

def sumFin [CommRing α] : {n : Nat} → (Fin n → α) → α
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (finTail f)

def prodFin [CommRing α] : {n : Nat} → (Fin n → α) → α
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFin (finTail f)

section FinAlg

variable {α : Type u} [CommRing α]

@[simp] theorem sumFin_zero (f : Fin 0 → α) : sumFin f = 0 := rfl
@[simp] theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → α) :
    sumFin f = f 0 + sumFin (finTail f) := rfl

@[simp] theorem prodFin_zero (f : Fin 0 → α) : prodFin f = 1 := rfl
@[simp] theorem prodFin_succ {n : Nat} (f : Fin (n + 1) → α) :
    prodFin f = f 0 * prodFin (finTail f) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_eq_zero {n : Nat} {f : Fin n → α} (h : ∀ i, f i = 0) : sumFin f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, h 0, ih (f := finTail f) (fun j => h j.succ), CommRing.zero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → α) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [CommRing.add_zero]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (finTail f) (finTail g)]
    calc (f 0 + g 0) + (sumFin (finTail f) + sumFin (finTail g))
        = f 0 + (g 0 + sumFin (finTail f)) + sumFin (finTail g) := by
            rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (g 0), ← CommRing.add_assoc]
      _ = f 0 + (sumFin (finTail f) + g 0) + sumFin (finTail g) := by
            rw [CommRing.add_comm (g 0)]
      _ = (f 0 + sumFin (finTail f)) + (g 0 + sumFin (finTail g)) := by
            rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (f 0)]

theorem sumFin_mul_left {n : Nat} (c : α) (f : Fin n → α) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [CommRing.mul_zero]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (finTail f), CommRing.left_distrib]

theorem sumFin_mul_right {n : Nat} (f : Fin n → α) (c : α) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [CommRing.zero_mul]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (finTail f), CommRing.right_distrib]

theorem sumFin_neg {n : Nat} (f : Fin n → α) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => simp [CommRing.neg_zero]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (finTail f), CommRing.neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → α) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  simp only [CommRing.sub_eq_add_neg]
  rw [sumFin_add, sumFin_neg]

theorem sumFin_succAbove {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → α) :
    sumFin f = f p + sumFin (fun j : Fin n => f (finSuccAbove p j)) := by
  induction n with
  | zero =>
    have hp : p = 0 := Fin.ext (by omega)
    subst hp
    simp [sumFin_succ, sumFin_zero]
  | succ n ih =>
    cases p using Fin.cases with
    | zero =>
      rw [sumFin_succ]
      congr 1
    | succ q =>
      rw [sumFin_succ, ih q (finTail f)]
      have hsucc : ∀ j : Fin n, finSuccAbove (Fin.succ q) j.succ = Fin.succ (finSuccAbove q j) := by
        intro j
        apply Fin.ext
        simp only [finSuccAbove, Fin.val_succ]
        split <;> split
        · simp
        · omega
        · omega
        · simp
      have h0 : finSuccAbove (Fin.succ q) 0 = 0 := by
        apply Fin.ext
        simp [finSuccAbove]
      rw [sumFin_succ (fun j : Fin (n + 1) => f (finSuccAbove (Fin.succ q) j))]
      rw [h0]
      have htail : sumFin (finTail (fun j : Fin (n + 1) => f (finSuccAbove (Fin.succ q) j))) =
                   sumFin (fun j : Fin n => finTail f (finSuccAbove q j)) := by
        apply sumFin_congr
        intro j
        exact congrArg f (hsucc j)
      rw [htail]
      calc f 0 + (finTail f q + sumFin (fun j : Fin n => finTail f (finSuccAbove q j)))
          = (f 0 + f q.succ) + sumFin (fun j : Fin n => finTail f (finSuccAbove q j)) := by
              rw [← CommRing.add_assoc]
        _ = (f q.succ + f 0) + sumFin (fun j : Fin n => finTail f (finSuccAbove q j)) := by
              rw [CommRing.add_comm (f 0)]
        _ = f q.succ + (f 0 + sumFin (fun j : Fin n => finTail f (finSuccAbove q j))) := by
              rw [CommRing.add_assoc]

theorem prodFin_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    prodFin f = prodFin g := by
  have : f = g := funext h
  rw [this]

theorem prodFin_eq_zero_of_exists {n : Nat} {f : Fin n → α} (i : Fin n) (hi : f i = 0) :
    prodFin f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [prodFin_succ, hi, CommRing.zero_mul]
    | succ j => rw [prodFin_succ, ih j hi, CommRing.mul_zero]

theorem prodFin_one {n : Nat} : prodFin (fun _ : Fin n => (1 : α)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodFin_succ, CommRing.one_mul]
    exact ih

end FinAlg

/-! ## 3. Finite Fields and Constructive Prime Fields `ZMod p` -/

class FiniteField (F : Type u) extends Field F where
  elems : List F
  nodup : elems.Nodup
  complete : ∀ x : F, x ∈ elems

def FiniteField.card (F : Type u) [FiniteField F] : Nat :=
  (FiniteField.elems (F := F)).length

theorem FiniteField.two_le_card (F : Type u) [FiniteField F] [DecidableEq F] :
    2 ≤ FiniteField.card F := by
  have hnd : ([(0 : F), 1]).Nodup := by
    rw [List.nodup_cons]
    constructor
    · simp [Field.zero_ne_one]
    · exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  have hsub : ∀ x ∈ ([(0 : F), 1]), x ∈ FiniteField.elems := by
    intro x _; exact FiniteField.complete x
  exact length_le_of_subset_nodup hnd hsub

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Extended Euclidean algorithm returning `(x, y)` such that `a * x + b * y = Nat.gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let q : Int := Int.ofNat (a / (b + 1))
    let (x', y') := extGcd (b + 1) (a % (b + 1))
    (y', x' - q * y')
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

theorem extGcd_spec (a b : Nat) :
    let p := extGcd a b
    (a : Int) * p.1 + (b : Int) * p.2 = (Nat.gcd a b : Int) := by
  match b with
  | 0 =>
    simp [extGcd]
  | b + 1 =>
    simp only [extGcd]
    have ih := extGcd_spec (b + 1) (a % (b + 1))
    let r := a % (b + 1)
    let q := a / (b + 1)
    have hdiv : (a : Int) = ((b + 1 : Nat) : Int) * (q : Int) + (r : Int) := by
      have hnat : (b + 1) * q + r = a := Nat.div_add_mod a (b + 1)
      have hcast := congrArg (fun k : Nat => (k : Int)) hnat.symm
      simpa only [Int.natCast_add, Int.natCast_mul] using hcast
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) r := by
      rw [Nat.gcd_comm a (b + 1), Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← ih]
    let x' := (extGcd (b + 1) r).1
    let y' := (extGcd (b + 1) r).2
    show (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - (q : Int) * y') =
         ((b + 1 : Nat) : Int) * x' + (r : Int) * y'
    rw [hdiv]
    calc (((b + 1 : Nat) : Int) * (q : Int) + (r : Int)) * y' + ((b + 1 : Nat) : Int) * (x' - (q : Int) * y')
        = ((b + 1 : Nat) : Int) * (q : Int) * y' + (r : Int) * y' + (((b + 1 : Nat) : Int) * x' - ((b + 1 : Nat) : Int) * ((q : Int) * y')) := by
            rw [Int.add_mul, Int.mul_sub]
      _ = ((b + 1 : Nat) : Int) * x' + (r : Int) * y' := by
            have hassoc : ((b + 1 : Nat) : Int) * ((q : Int) * y') = ((b + 1 : Nat) : Int) * (q : Int) * y' :=
              (Int.mul_assoc _ _ _).symm
            rw [hassoc]; omega
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

theorem prime_gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hd with h1 | hp_eq
  · exact h1
  · exfalso
    have hda : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp_eq] at hda
    exact hnd hda

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  if ha : p ∣ a then
    exact Or.inl ha
  else
    right
    have hg : Nat.gcd p a = 1 := prime_gcd_eq_one_of_not_dvd hp ha
    have hbez := extGcd_spec p a
    rw [hg] at hbez
    obtain ⟨k, hk⟩ := h
    let x := (extGcd p a).1
    let y := (extGcd p a).2
    have hbez' : (p : Int) * x + (a : Int) * y = 1 := hbez
    have hb_eq : (b : Int) = (p : Int) * (x * (b : Int) + y * (k : Int)) := by
      have hab : ((a * b : Nat) : Int) = (p : Int) * (k : Int) := by
        rw [hk, Int.natCast_mul]
      have h1 : ((p : Int) * x + (a : Int) * y) * (b : Int) = (1 : Int) * (b : Int) :=
        congrArg (· * (b : Int)) hbez'
      rw [Int.one_mul, Int.add_mul] at h1
      have h2 : (a : Int) * y * (b : Int) = (p : Int) * (y * (k : Int)) := by
        calc (a : Int) * y * (b : Int)
            = y * ((a : Int) * (b : Int)) := by ac_rfl
          _ = y * ((p : Int) * (k : Int)) := by rw [← Int.natCast_mul, hab]
          _ = (p : Int) * (y * (k : Int)) := by ac_rfl
      have h3 : (p : Int) * x * (b : Int) = (p : Int) * (x * (b : Int)) := Int.mul_assoc _ _ _
      rw [h3, h2, ← Int.mul_add] at h1
      exact h1.symm
    have hmod : (b : Int) % (p : Int) = 0 := by
      rw [hb_eq, Int.mul_emod_right]
    have hnat_mod : b % p = 0 := by
      have : ((b % p : Nat) : Int) = (b : Int) % (p : Int) := by
        rw [Int.natCast_emod]
      omega
    exact Nat.dvd_of_mod_eq_zero hnat_mod

/-- Elements of the prime field `ℤ/pℤ`. -/
structure ZMod (p : Nat) where
  val : Nat
  isLt : val < p
deriving DecidableEq

namespace ZMod

theorem ext {p : Nat} {a b : ZMod p} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

def ofNat (p : Nat) [NeZero p] (n : Nat) : ZMod p :=
  ⟨n % p, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne p))⟩

instance (p : Nat) [NeZero p] : Zero (ZMod p) := ⟨ofNat p 0⟩
instance (p : Nat) [NeZero p] : One (ZMod p) := ⟨ofNat p 1⟩
instance (p : Nat) : Add (ZMod p) :=
  ⟨fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩⟩
instance (p : Nat) [NeZero p] : Mul (ZMod p) := ⟨fun a b => ofNat p (a.val * b.val)⟩
instance (p : Nat) [NeZero p] : Neg (ZMod p) := ⟨fun a => ofNat p (p - a.val)⟩

theorem zero_val (p : Nat) [NeZero p] : (0 : ZMod p).val = 0 :=
  Nat.zero_mod p

theorem one_val (p : Nat) [NeZero p] : (1 : ZMod p).val = 1 % p := rfl

theorem add_val {p : Nat} (a b : ZMod p) :
    (a + b).val = (a.val + b.val) % p := rfl

theorem mul_val {p : Nat} [NeZero p] (a b : ZMod p) :
    (a * b).val = (a.val * b.val) % p := rfl

theorem neg_val {p : Nat} [NeZero p] (a : ZMod p) :
    (-a).val = (p - a.val) % p := rfl

instance instCommRing (p : Nat) [NeZero p] : CommRing (ZMod p) where
  add_assoc a b c := by
    apply ext
    simp only [add_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply ext
    simp only [add_val, zero_val, Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_comm a b := by
    apply ext
    simp only [add_val, Nat.add_comm]
  add_neg_cancel a := by
    apply ext
    simp only [add_val, neg_val, zero_val, Nat.add_mod_mod]
    have hlt := a.isLt
    have hsum : a.val + (p - a.val) = p := by omega
    rw [hsum, Nat.mod_self]
  mul_assoc a b c := by
    apply ext
    simp only [mul_val, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul a := by
    apply ext
    simp only [mul_val, one_val, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_comm a b := by
    apply ext
    simp only [mul_val, Nat.mul_comm]
  left_distrib a b c := by
    apply ext
    simp only [mul_val, add_val, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem natCast_val {p : Nat} [NeZero p] (n : Nat) :
    (natCast n : ZMod p).val = n % p := by
  induction n with
  | zero => exact zero_val p
  | succ n ih =>
    show ((natCast n : ZMod p) + (1 : ZMod p)).val = (n + 1) % p
    rw [add_val, ih, one_val, Nat.mod_add_mod, Nat.add_mod_mod]

theorem natCast_eq_zero_iff {p : Nat} [NeZero p] (n : Nat) :
    (natCast n : ZMod p) = 0 ↔ p ∣ n := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [natCast_val, zero_val] at hv
    exact Nat.dvd_of_mod_eq_zero hv
  · intro h
    apply ext
    rw [natCast_val, zero_val]
    exact Nat.mod_eq_zero_of_dvd h

/-- Constructive multiplicative inverse in `ZMod p` via extended GCD. -/
def invMod (p : Nat) [NeZero p] (a : ZMod p) : ZMod p :=
  if a.val = 0 then 0
  else
    let y : Int := (extGcd p a.val).2
    let r : Int := y % (p : Int)
    ofNat p r.toNat

theorem invMod_mul_cancel {p : Nat} (hp : IsPrime p) [NeZero p] (a : ZMod p) (ha : a ≠ 0) :
    a * invMod p a = 1 := by
  have hval_ne : a.val ≠ 0 := by
    intro h
    apply ha
    apply ext
    rw [h, zero_val]
  have hnd : ¬ (p ∣ a.val) := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    cases k with
    | zero => exact hval_ne (by omega)
    | succ k => have := a.isLt; have : p * (k + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k); omega
  have hg : Nat.gcd p a.val = 1 := prime_gcd_eq_one_of_not_dvd hp hnd
  have hbez := extGcd_spec p a.val
  rw [hg] at hbez
  let x : Int := (extGcd p a.val).1
  let y : Int := (extGcd p a.val).2
  have hbez' : (p : Int) * x + (a.val : Int) * y = 1 := hbez
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hr_nonneg : 0 ≤ y % (p : Int) := Int.emod_nonneg y (by omega)
  have hr_lt : y % (p : Int) < (p : Int) := Int.emod_lt_of_pos y hp_pos
  have hr_cast : ((y % (p : Int)).toNat : Int) = y % (p : Int) :=
    Int.toNat_of_nonneg hr_nonneg
  have hinv_val : (invMod p a).val = (y % (p : Int)).toNat := by
    simp only [invMod, hval_ne, ↓reduceIte, ofNat]
    have htoNat_lt : (y % (p : Int)).toNat < p := by omega
    exact Nat.mod_eq_of_lt htoNat_lt
  apply ext
  rw [mul_val, hinv_val, one_val]
  have hmod_int : (((a.val * (y % (p : Int)).toNat : Nat) : Int)) % (p : Int) = (1 : Int) % (p : Int) := by
    rw [Int.natCast_mul, hr_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a.val : Int) * y = 1 - (p : Int) * x := by omega
    rw [h1]
    have h2 : (1 - (p : Int) * x) = 1 + (p : Int) * (-x) := by
      rw [Int.mul_neg]; omega
    rw [h2, Int.add_mul_emod_self_left]
  have hL : ((a.val * (y % (p : Int)).toNat % p : Nat) : Int) =
            ((a.val * (y % (p : Int)).toNat : Nat) : Int) % (p : Int) := by
    rw [Int.natCast_emod]
  have hR : ((1 % p : Nat) : Int) = (1 : Int) % (p : Int) := by
    rw [Int.natCast_emod]; rfl
  omega

@[instance_reducible]
def mkField {p : Nat} (hp : IsPrime p) : Field (ZMod p) :=
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  { toCommRing := instCommRing p
    inv := invMod p
    zero_ne_one := by
      intro h
      have hv := congrArg ZMod.val h
      rw [zero_val, one_val] at hv
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
      omega
    mul_inv_cancel := fun a ha => invMod_mul_cancel hp a ha
    inv_zero := by
      simp [invMod, zero_val] }

def allElems (p : Nat) : List (ZMod p) :=
  (finList p).map (fun i => ⟨i.val, i.isLt⟩)

theorem allElems_length (p : Nat) : (allElems p).length = p := by
  simp [allElems, finList_length]

theorem allElems_nodup (p : Nat) : (allElems p).Nodup := by
  apply (finList_nodup p).map (fun i => (⟨i.val, i.isLt⟩ : ZMod p))
  intro a b hne h
  apply hne
  exact Fin.ext (congrArg ZMod.val h)

theorem mem_allElems {p : Nat} (x : ZMod p) : x ∈ allElems p := by
  have hmem : (⟨x.val, x.isLt⟩ : Fin p) ∈ finList p := mem_finList _
  exact List.mem_map_of_mem hmem

@[instance_reducible]
def mkFiniteField {p : Nat} (hp : IsPrime p) : FiniteField (ZMod p) :=
  { toField := mkField hp
    elems := allElems p
    nodup := allElems_nodup p
    complete := mem_allElems }

end ZMod

/-! ## 4. Binomial Coefficients, Factorials, and Combinatorial Identities -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

@[simp] theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose_succ_succ, ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ_succ, ih, choose_eq_zero_of_lt (by omega)]

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, choose_zero_right, ih, Nat.add_comm]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_zero_right, fact]
    | succ k =>
      if hkn : k + 1 = n + 1 then
        have : k = n := by omega
        subst this
        rw [choose_self, Nat.sub_self]
        simp [fact]
      else
        have h1 : k ≤ n := by omega
        have h2 : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        rw [choose_succ_succ, hsub, Nat.add_mul, Nat.add_mul]
        have t1 : choose n k * fact (k + 1) * fact (n - k) =
                  (k + 1) * fact n := by
          have ih1 := ih k h1
          calc choose n k * fact (k + 1) * fact (n - k)
              = choose n k * ((k + 1) * fact k) * fact (n - k) := rfl
            _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by ac_rfl
            _ = (k + 1) * fact n := by rw [ih1]
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) =
                  (n - k) * fact n := by
          have ih2 := ih (k + 1) h2
          calc choose n (k + 1) * fact (k + 1) * fact (n - k)
              = choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
                  rw [hsub1]; rfl
            _ = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
            _ = (n - k) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_mul_choose (i k j : Nat) :
    choose (i + k) k * choose (i + k + j) j =
    choose (k + j) k * choose (i + k + j) (k + j) := by
  have h1 := choose_mul_fact (i + k) k (by omega)
  have h2 := choose_mul_fact (i + k + j) j (by omega)
  have h3 := choose_mul_fact (k + j) k (by omega)
  have h4 := choose_mul_fact (i + k + j) (k + j) (by omega)
  have hs1 : i + k - k = i := by omega
  have hs2 : i + k + j - j = i + k := by omega
  have hs3 : k + j - k = j := by omega
  have hs4 : i + k + j - (k + j) = i := by omega
  rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
  let P := fact i * fact k * fact j
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos (fact_pos i) (fact_pos k)) (fact_pos j)
  apply Nat.eq_of_mul_eq_mul_right hP_pos
  have hL : choose (i + k) k * choose (i + k + j) j * P = fact (i + k + j) := by
    calc choose (i + k) k * choose (i + k + j) j * (fact i * fact k * fact j)
        = (choose (i + k) k * fact k * fact i) * (choose (i + k + j) j * fact j) := by
            ac_rfl
      _ = fact (i + k) * (choose (i + k + j) j * fact j) := by rw [h1]
      _ = choose (i + k + j) j * fact j * fact (i + k) := by ac_rfl
      _ = fact (i + k + j) := h2
  have hR : choose (k + j) k * choose (i + k + j) (k + j) * P = fact (i + k + j) := by
    calc choose (k + j) k * choose (i + k + j) (k + j) * (fact i * fact k * fact j)
        = (choose (k + j) k * fact k * fact j) * (choose (i + k + j) (k + j) * fact i) := by
            ac_rfl
      _ = fact (k + j) * (choose (i + k + j) (k + j) * fact i) := by rw [h3]
      _ = choose (i + k + j) (k + j) * fact (k + j) * fact i := by ac_rfl
      _ = fact (i + k + j) := h4
  rw [hL, hR]

theorem choose_pred_mul (m k : Nat) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    choose m (k - 1) * (m + 1 - k) = choose m k * k := by
  have h1 := choose_mul_fact m (k - 1) (by omega)
  have h2 := choose_mul_fact m k hkm
  have hsub1 : m - (k - 1) = (m - k) + 1 := by omega
  have hsub2 : m + 1 - k = (m - k) + 1 := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  let P := fact (k - 1) * fact (m - k)
  have hP_pos : 0 < P := Nat.mul_pos (fact_pos (k - 1)) (fact_pos (m - k))
  apply Nat.eq_of_mul_eq_mul_right hP_pos
  have hL : choose m (k - 1) * (m + 1 - k) * P = fact m := by
    calc choose m (k - 1) * (m + 1 - k) * (fact (k - 1) * fact (m - k))
        = choose m (k - 1) * fact (k - 1) * ((m + 1 - k) * fact (m - k)) := by ac_rfl
      _ = choose m (k - 1) * fact (k - 1) * fact (m - (k - 1)) := by
            rw [hsub1, hsub2]; rfl
      _ = fact m := h1
  have hR : choose m k * k * P = fact m := by
    calc choose m k * k * (fact (k - 1) * fact (m - k))
        = choose m k * (k * fact (k - 1)) * fact (m - k) := by ac_rfl
      _ = choose m k * fact k * fact (m - k) := by
            have hf : k * fact (k - 1) = fact k := by
              conv => rhs; rw [hk_eq]
              simp only [fact]; rw [← hk_eq]
            rw [hf]
      _ = fact m := h2
  rw [hL, hR]

theorem not_dvd_fact_of_lt {p n : Nat} (hp : IsPrime p) (h : n < p) : ¬ (p ∣ fact n) := by
  induction n with
  | zero =>
    intro hd
    have hle : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hd
    have := hp.1
    omega
  | succ n ih =>
    intro hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · have hle : p ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact ih (by omega) h2

theorem not_dvd_choose_of_lt {p n k : Nat} (hp : IsPrime p) (hkn : k ≤ n) (hnp : n < p) :
    ¬ (p ∣ choose n k) := by
  intro hd
  have hfact := choose_mul_fact n k hkn
  have hd_fact : p ∣ fact n := by
    rw [← hfact]
    obtain ⟨c, hc⟩ := hd
    exact ⟨c * fact k * fact (n - k), by rw [hc]; ac_rfl⟩
  exact not_dvd_fact_of_lt hp hnp hd_fact

theorem list_range_succ_eq_cons (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc List.range (m + 2)
        = List.range (m + 1) ++ [m + 1] := List.range_succ
      _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
      _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := List.cons_append
      _ = 0 :: (List.range m ++ [m]).map (· + 1) := by simp
      _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]

theorem nat_list_sum_range_choose (n d : Nat) :
    ((List.range (d + 1)).map (fun k => choose (n + (d - k)) n)).sum =
    choose (n + 1 + d) (n + 1) := by
  induction d with
  | zero =>
    simp [List.range_succ, choose_self, choose_eq_zero_of_lt]
  | succ d ih =>
    rw [list_range_succ_eq_cons (d + 1), List.map_cons, List.sum_cons, List.map_map]
    have hcongr : (List.range (d + 1)).map ((fun k => choose (n + (d + 1 - k)) n) ∘ (· + 1)) =
                  (List.range (d + 1)).map (fun k => choose (n + (d - k)) n) := by
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : d + 1 - (k + 1) = d - k := by omega
      rw [this]
    rw [hcongr, ih]
    have h1 : n + (d + 1 - 0) = n + d + 1 := by omega
    have h2 : n + 1 + (d + 1) = (n + d + 1) + 1 := by omega
    have h3 : n + 1 + d = n + d + 1 := by omega
    rw [h1, h2, h3]
    exact (choose_succ_succ (n + d + 1) n).symm

/-- Rising factorial `m * (m + 1) * ... * (m + n - 1) = fact n * choose (n + m - 1) n`. -/
def risingFact (m : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => risingFact m n * (m + n)

theorem choose_mul_fact_eq_risingFact (m n : Nat) (hm : 1 ≤ m) :
    choose (n + m - 1) n * fact n = risingFact m n := by
  induction n with
  | zero => simp [risingFact, fact]
  | succ n ih =>
    have h1 := choose_mul_fact (n + 1 + m - 1) (n + 1) (by omega)
    have h2 := choose_mul_fact (n + m - 1) n (by omega)
    have hs1 : n + 1 + m - 1 - (n + 1) = m - 1 := by omega
    have hs2 : n + m - 1 - n = m - 1 := by omega
    have htop : n + 1 + m - 1 = (n + m - 1) + 1 := by omega
    have hval : (n + m - 1) + 1 = m + n := by omega
    rw [hs1] at h1; rw [hs2] at h2
    have hpos : 0 < fact (m - 1) := fact_pos (m - 1)
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, htop, fact, hval, ← h2]
    rw [risingFact, ← ih]
    ac_rfl

theorem pow_le_risingFact (m n : Nat) : m ^ n ≤ risingFact m n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, risingFact]
    exact Nat.mul_le_mul ih (by omega)

theorem risingFact_le_pow (m n : Nat) : risingFact m n ≤ (m + n) ^ n := by
  have hgen : ∀ k, k ≤ n → risingFact m k ≤ (m + n) ^ k := by
    intro k hk
    induction k with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      rw [risingFact, Nat.pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact hgen n (Nat.le_refl n)

/-- Elementary `Nat` binomial-tail bound: for `n ≤ x`, `(x + n)^k ≤ x^k + n * 3^k * x^(k - 1)`. -/
theorem add_pow_le_main_plus_tail (x n k : Nat) (hnx : n ≤ x) :
    (x + n) ^ k ≤ x ^ k + n * (3 ^ k) * x ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      omega
    | succ k =>
      have hk1 : (k + 1) - 1 = k := by omega
      have hk2 : (k + 2) - 1 = k + 1 := by omega
      rw [hk1] at ih
      change (x + n) ^ (k + 2) ≤ x ^ (k + 2) + n * 3 ^ (k + 2) * x ^ ((k + 2) - 1)
      rw [hk2]
      have hmul : (x + n) ^ (k + 2) ≤ (x + n) * (x ^ (k + 1) + n * 3 ^ (k + 1) * x ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left (x + n) ih
      have hnx2 : n * (n * 3 ^ (k + 1) * x ^ k) ≤ n * 3 ^ (k + 1) * x ^ (k + 1) := by
        calc n * (n * 3 ^ (k + 1) * x ^ k)
            = (n * 3 ^ (k + 1) * x ^ k) * n := Nat.mul_comm _ _
          _ ≤ (n * 3 ^ (k + 1) * x ^ k) * x := Nat.mul_le_mul_left _ hnx
          _ = n * 3 ^ (k + 1) * (x ^ k * x) := by ac_rfl
          _ = n * 3 ^ (k + 1) * x ^ (k + 1) := by rw [← Nat.pow_succ]
      have hx1 : x * (n * 3 ^ (k + 1) * x ^ k) = n * 3 ^ (k + 1) * x ^ (k + 1) := by
        calc x * (n * 3 ^ (k + 1) * x ^ k)
            = n * 3 ^ (k + 1) * (x ^ k * x) := by ac_rfl
          _ = n * 3 ^ (k + 1) * x ^ (k + 1) := by rw [← Nat.pow_succ]
      have hpowx : x * x ^ (k + 1) = x ^ (k + 2) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      have h3ge : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by omega)
      have h3step : 1 + 3 ^ (k + 1) + 3 ^ (k + 1) ≤ 3 ^ (k + 2) := by
        have h3eq : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := Nat.pow_succ 3 (k + 1)
        omega
      have hcoeff : n * x ^ (k + 1) + n * 3 ^ (k + 1) * x ^ (k + 1) + n * 3 ^ (k + 1) * x ^ (k + 1) ≤
                    n * 3 ^ (k + 2) * x ^ (k + 1) := by
        have hfact : n * x ^ (k + 1) + n * 3 ^ (k + 1) * x ^ (k + 1) + n * 3 ^ (k + 1) * x ^ (k + 1) =
                     n * (1 + 3 ^ (k + 1) + 3 ^ (k + 1)) * x ^ (k + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one]
        rw [hfact]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n h3step)
      have hexp : (x + n) * (x ^ (k + 1) + n * 3 ^ (k + 1) * x ^ k) =
                  x * x ^ (k + 1) + (x * (n * 3 ^ (k + 1) * x ^ k) + (n * x ^ (k + 1) + n * (n * 3 ^ (k + 1) * x ^ k))) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [hexp, hpowx, hx1] at hmul
      omega

end PolyMethod
