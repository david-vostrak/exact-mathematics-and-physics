-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# Algebraic & Number-Theoretic Foundations (Init-Only, Choice-Free)

Constructive definitions of `CommRing`, `Field`, `FiniteField`, prime fields `ZMod p`,
permutation-invariant finite sums/products, `Fin` indexing, constructive prime factorization
existence, Euclid's prime lower-bound generator, and integer-to-`ZMod p` reductions,
with zero external dependencies and zero `Classical.choice`.
-/

namespace PolyExt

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

theorem nsmul_mul_left (n : Nat) (a b : α) : nsmul n a * b = nsmul n (a * b) := by
  induction n with
  | zero => rw [nsmul_zero, nsmul_zero, zero_mul]
  | succ n ih => rw [nsmul_succ, nsmul_succ, right_distrib, ih]

theorem nsmul_eq_natCast_mul (n : Nat) (a : α) : nsmul n a = natCast n * a := by
  rw [natCast, nsmul_mul_left, one_mul]

theorem natCast_zero : (natCast 0 : α) = 0 := rfl
theorem natCast_one : (natCast 1 : α) = 1 := nsmul_one 1
theorem natCast_succ (n : Nat) : (natCast (n + 1) : α) = natCast n + 1 := rfl

theorem natCast_add (m n : Nat) : (natCast (m + n) : α) = natCast m + natCast n :=
  nsmul_add m n 1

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

theorem neg_one_npow_even {k : Nat} (hk : k % 2 = 0) : ((-1 : α) ^ k) = 1 := by
  have h2 : k = 2 * (k / 2) := by omega
  rw [h2]
  induction (k / 2) with
  | zero => rfl
  | succ m ih =>
    have hm : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hm, npow_succ, npow_succ, ih, one_mul, neg_one_mul, neg_neg]

theorem neg_one_npow_odd {k : Nat} (hk : k % 2 = 1) : ((-1 : α) ^ k) = -1 := by
  have h2 : k = 2 * (k / 2) + 1 := by omega
  rw [h2, npow_succ]
  have hev : (2 * (k / 2)) % 2 = 0 := by omega
  rw [neg_one_npow_even hev, one_mul]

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

end FieldDec

/-! ## 2. List Utilities, Permutations, Finite Sums/Products, and `Fin` Indexing -/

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

theorem listSum_perm {l1 l2 : List α} (h : l1.Perm l2) : listSum l1 = listSum l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [listSum_cons, listSum_cons, ih]
  | swap x y l =>
    simp only [listSum_cons]
    rw [← CommRing.add_assoc, CommRing.add_comm y x, CommRing.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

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

theorem listSum_map_const {l : List β} (c : α) :
    listSum (l.map (fun _ => c)) = nsmul l.length c := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.map_cons, listSum_cons, List.length_cons, CommRing.nsmul_succ, ih, CommRing.add_comm]

theorem listSum_map_one {l : List β} :
    listSum (l.map (fun _ => (1 : α))) = natCast l.length :=
  listSum_map_const (1 : α)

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

theorem listSum_filter_add_not (l : List β) (p : β → Bool) (f : β → α) :
    listSum ((l.filter p).map f) + listSum ((l.filter (fun x => !p x)).map f) =
    listSum (l.map f) := by
  induction l with
  | nil => simp [listSum, CommRing.zero_add]
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, hpx, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
                 List.map_cons, listSum_cons]
      rw [CommRing.add_assoc, ih]
    | false =>
      simp only [List.filter_cons, hpx, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                 List.map_cons, listSum_cons]
      calc listSum ((xs.filter p).map f) + (f x + listSum ((xs.filter (fun y => !p y)).map f))
          = (listSum ((xs.filter p).map f) + f x) + listSum ((xs.filter (fun y => !p y)).map f) := by
              rw [← CommRing.add_assoc]
        _ = (f x + listSum ((xs.filter p).map f)) + listSum ((xs.filter (fun y => !p y)).map f) := by
              rw [CommRing.add_comm (listSum _)]
        _ = f x + (listSum ((xs.filter p).map f) + listSum ((xs.filter (fun y => !p y)).map f)) := by
              rw [CommRing.add_assoc]
        _ = f x + listSum (xs.map f) := by rw [ih]

theorem listProd_nil : listProd ([] : List α) = 1 := rfl
theorem listProd_cons (x : α) (xs : List α) : listProd (x :: xs) = x * listProd xs := rfl

theorem listProd_append (xs ys : List α) : listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd, CommRing.one_mul]
  | cons x xs ih => simp [listProd, ih, CommRing.mul_assoc]

theorem listProd_perm {l1 l2 : List α} (h : l1.Perm l2) : listProd l1 = listProd l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [listProd_cons, listProd_cons, ih]
  | swap x y l =>
    simp only [listProd_cons]
    rw [← CommRing.mul_assoc, CommRing.mul_comm y x, CommRing.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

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

theorem listProd_map_const_mul {l : List β} (c : α) (f : β → α) :
    listProd (l.map (fun x => c * f x)) = c ^ l.length * listProd (l.map f) := by
  induction l with
  | nil => simp [listProd, CommRing.npow_zero, CommRing.one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, listProd_cons, List.length_cons, CommRing.npow_succ, ih]
    calc (c * f x) * (c ^ xs.length * listProd (xs.map f))
        = c * (f x * c ^ xs.length) * listProd (xs.map f) := by
            rw [CommRing.mul_assoc, CommRing.mul_assoc, ← CommRing.mul_assoc (f x), ← CommRing.mul_assoc]
      _ = c * (c ^ xs.length * f x) * listProd (xs.map f) := by
            rw [CommRing.mul_comm (f x)]
      _ = (c ^ xs.length * c) * (f x * listProd (xs.map f)) := by
            rw [CommRing.mul_assoc, CommRing.mul_assoc, ← CommRing.mul_assoc c (c ^ xs.length),
                CommRing.mul_comm c (c ^ xs.length)]

theorem listProd_ne_zero_of_all_ne_zero {K : Type u} [Field K] [DecidableEq K] {l : List K}
    (h : ∀ x ∈ l, x ≠ 0) : listProd l ≠ 0 := by
  induction l with
  | nil =>
    rw [listProd_nil]
    exact fun h1 => Field.zero_ne_one h1.symm
  | cons x xs ih =>
    rw [listProd_cons]
    exact field_mul_ne_zero (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

end ListAlg

theorem mem_erase_of_ne_cf [DecidableEq α] {x y : α} {l : List α} (hne : y ≠ x) :
    y ∈ l.erase x ↔ y ∈ l := by
  induction l with
  | nil => simp [List.erase]
  | cons a as ih =>
    simp only [List.erase_cons]
    if hax : a == x then
      have heq : a = x := eq_of_beq hax
      subst heq
      simp only [hax, ↓reduceIte, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun h' => absurd h' hne) id⟩
    else
      have hfalse : (a == x) = false := Bool.eq_false_iff.mpr hax
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem perm_cons_erase_cf [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    (x :: l.erase x).Perm l := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.erase_cons]
    if hax : a == x then
      have heq : a = x := eq_of_beq hax
      subst heq
      simp only [hax, ↓reduceIte]
      exact List.Perm.refl _
    else
      have hfalse : (a == x) = false := Bool.eq_false_iff.mpr hax
      have hne : x ≠ a := fun h => hax (by rw [h]; exact beq_self_eq_true a)
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hx_as : x ∈ as := by
        cases hx with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      exact (List.Perm.swap a x (as.erase x)).trans (List.Perm.cons a (ih hx_as))

theorem perm_of_nodup_iff [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have hy : y ∈ ([] : List α) := (hmem y).mpr (List.Mem.head _)
      cases hy
  | cons x xs ih =>
    have ⟨hx_notin, hxs⟩ := List.nodup_cons.mp h1
    have hx_l2 : x ∈ l2 := (hmem x).mp (List.Mem.head _)
    have hperm_l2 : (x :: l2.erase x).Perm l2 := perm_cons_erase_cf hx_l2
    have hnd_er : (l2.erase x).Nodup := h2.erase x
    have hmem_er : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => hx_notin (h ▸ hy)
        exact (mem_erase_of_ne_cf hne).mpr ((hmem y).mp (List.Mem.tail _ hy))
      · intro hy
        have hne : y ≠ x := by
          intro h; subst h
          have hnd2 := hperm_l2.nodup_iff.mpr h2
          exact (List.nodup_cons.mp hnd2).1 hy
        have hyl2 : y ∈ l2 := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((hmem y).mpr hyl2) with rfl | htail
        · exact absurd rfl hne
        · exact htail
    have hih : xs.Perm (l2.erase x) := ih hxs hnd_er hmem_er
    exact (List.Perm.cons x hih).trans hperm_l2

theorem length_filter_add_not (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x with
    | true => simp [hpx]; omega
    | false => simp [hpx]; omega

theorem length_filter_mem_eq_of_nodup [DecidableEq α] {L B : List α}
    (hL : L.Nodup) (hB : B.Nodup) (hsub : ∀ x ∈ B, x ∈ L) :
    (L.filter (fun x => decide (x ∈ B))).length = B.length := by
  have hnd_f : (L.filter (fun x => decide (x ∈ B))).Nodup := hL.filter _
  have hmem : ∀ x, x ∈ L.filter (fun x => decide (x ∈ B)) ↔ x ∈ B := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨hsub x hx, hx⟩⟩
  exact (perm_of_nodup_iff hnd_f hB hmem).length_eq

theorem length_filter_not_mem_of_nodup [DecidableEq α] {L B : List α}
    (hL : L.Nodup) (hB : B.Nodup) (hsub : ∀ x ∈ B, x ∈ L) :
    (L.filter (fun x => decide (x ∉ B))).length + B.length = L.length := by
  have h1 := length_filter_add_not L (fun x => decide (x ∈ B))
  have h2 := length_filter_mem_eq_of_nodup hL hB hsub
  have hcongr : L.filter (fun x => !decide (x ∈ B)) = L.filter (fun x => decide (x ∉ B)) := by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      if hx : x ∈ B then
        simp [hx]
      else
        simp [hx]
  rw [hcongr, h2] at h1
  omega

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

@[simp] theorem sumFinNat_zero (f : Fin 0 → Nat) : sumFinNat f = 0 := rfl
@[simp] theorem sumFinNat_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFinNat f = f 0 + sumFinNat (finTail f) := rfl

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat_succ]
    rw [ih (finTail f) (finTail g)]
    omega

theorem sumFinNat_const (n c : Nat) : sumFinNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat_zero]
  | succ n ih =>
    rw [sumFinNat_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem sumFinNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFinNat (fun i => c * f i) = c * sumFinNat f := by
  induction n with
  | zero => simp [sumFinNat_zero]
  | succ n ih =>
    rw [sumFinNat_succ, sumFinNat_succ, ih (finTail f), Nat.mul_add]

theorem sumFinNat_le_sumFinNat {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat f ≤ sumFinNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFinNat_succ]
    exact Nat.add_le_add (h 0) (ih (fun j => h j.succ))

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

theorem sumFinNat_ite_eq {n : Nat} (u : Fin n) :
    sumFinNat (fun v : Fin n => if v = u then 1 else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    rw [sumFinNat_succ]
    cases u using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      have hz : sumFinNat (finTail (fun v : Fin (n + 1) => if v = 0 then 1 else 0)) = 0 := by
        rw [sumFinNat_eq_zero_iff]
        intro j
        simp [Fin.succ_ne_zero]
      rw [hz]
    | succ q =>
      have h0 : (0 : Fin (n + 1)) ≠ q.succ := (Fin.succ_ne_zero q).symm
      simp only [h0, ↓reduceIte, Nat.zero_add]
      have htail : finTail (fun v : Fin (n + 1) => if v = q.succ then 1 else 0) =
                   (fun j : Fin n => if j = q then 1 else 0) := by
        funext j
        if hj : j = q then
          subst hj; simp
        else
          have hne : j.succ ≠ q.succ := fun h => hj (Fin.succ_inj.mp h)
          simp [hj, hne]
      rw [htail, ih q]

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

theorem sumFin_eq_listSum {n : Nat} (f : Fin n → α) :
    sumFin f = listSum ((finList n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, finList, List.map_cons, listSum_cons, List.map_map]
    exact congrArg (f 0 + ·) (ih (finTail f))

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

theorem prodFin_eq_listProd {n : Nat} (f : Fin n → α) :
    prodFin f = listProd ((finList n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodFin_succ, finList, List.map_cons, listProd_cons, List.map_map]
    exact congrArg (f 0 * ·) (ih (finTail f))

end FinAlg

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

theorem nodup_range_cf (m : Nat) : (List.range m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [list_range_succ_eq_cons, List.nodup_cons]
    refine ⟨?_, ih.map (· + 1) (fun _ _ hne h => hne (by omega))⟩
    intro h
    obtain ⟨k, _, hk⟩ := List.mem_map.mp h
    omega

/-! ## 3. Primes, Extended GCD, Euclid's Theorem, and `ZMod p` -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem dvd_fact_of_pos_le {m d : Nat} (hd : 1 ≤ d) (hdm : d ≤ m) : d ∣ fact m := by
  induction m with
  | zero => omega
  | succ m ih =>
    if heq : d = m + 1 then
      subst heq
      exact ⟨fact m, rfl⟩
    else
      obtain ⟨k, hk⟩ := ih (by omega)
      exact ⟨(m + 1) * k, by rw [fact, hk]; ac_rfl⟩

/-- Constructive existence of a prime factor for every `n ≥ 2`. -/
theorem exists_prime_dvd_of_two_le (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  suffices ∀ B m, m ≤ B → 2 ≤ m → ∃ p : Nat, IsPrime p ∧ p ∣ m from
    this n n (Nat.le_refl n) hn
  intro B
  induction B with
  | zero => intro m hm h2; exfalso; omega
  | succ B ih =>
    intro m hm h2
    if hall : ∀ d ∈ List.range m, 2 ≤ d → ¬ (d ∣ m) then
      refine ⟨m, ⟨h2, ?_⟩, Nat.dvd_refl m⟩
      intro d hd
      if hd1 : d = 1 then exact Or.inl hd1
      else if hdm : d = m then exact Or.inr hdm
      else
        exfalso
        have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
        have hd_pos : 0 < d := by
          cases d with
          | zero => obtain ⟨k, hk⟩ := hd; simp at hk; omega
          | succ _ => exact Nat.succ_pos _
        have hlt : d < m := by omega
        exact hall d (List.mem_range.mpr hlt) (by omega) hd
    else
      obtain ⟨d, hd_mem, hd_neg⟩ := exists_of_not_forall_mem hall
      have hd_lt : d < m := List.mem_range.mp hd_mem
      have hd_ge2 : 2 ≤ d := by
        if h : 2 ≤ d then exact h else exfalso; exact hd_neg (fun h' => absurd h' h)
      have hd_dvd : d ∣ m := by
        if h : d ∣ m then exact h else exfalso; exact hd_neg (fun _ => h)
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) hd_ge2
      exact ⟨p, hp, Nat.dvd_trans hpd hd_dvd⟩

/-- Euclid's Theorem (constructive): for every `M : Nat`, there exists a prime `p > M`. -/
theorem exists_prime_gt (M : Nat) : ∃ p : Nat, IsPrime p ∧ M < p := by
  have hfact_pos : 1 ≤ fact M := by
    induction M with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      rw [fact]
      have := Nat.mul_le_mul (Nat.succ_pos k) ih
      simpa using this
  have hge2 : 2 ≤ fact M + 1 := by omega
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd_of_two_le (fact M + 1) hge2
  refine ⟨p, hp, ?_⟩
  if hle : p ≤ M then
    exfalso
    have hp1 : 1 ≤ p := by have := hp.1; omega
    have hdf : p ∣ fact M := dvd_fact_of_pos_le hp1 hle
    obtain ⟨a, ha⟩ := hpdvd
    obtain ⟨b, hb⟩ := hdf
    have hdiff : p * (a - b) = 1 := by
      rw [Nat.mul_sub]
      omega
    have hple1 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one ⟨a - b, hdiff.symm⟩
    have := hp.1
    omega
  else omega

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
  | 0 => simp [extGcd]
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

theorem natCast_self {p : Nat} [NeZero p] : (natCast p : ZMod p) = 0 :=
  (natCast_eq_zero_iff p).mpr (Nat.dvd_refl p)

theorem ofNat_eq_natCast {p : Nat} [NeZero p] (n : Nat) :
    ofNat p n = (natCast n : ZMod p) := by
  apply ext
  rw [natCast_val]
  rfl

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

/-- Constructive ring projection `Int → ZMod p`. -/
def ofInt (p : Nat) [NeZero p] (z : Int) : ZMod p :=
  ofNat p (z % (p : Int)).toNat

theorem ofInt_val {p : Nat} [NeZero p] (z : Int) :
    ((ofInt p z).val : Int) = z % (p : Int) := by
  have hp_pos : (0 : Int) < (p : Int) := by
    have hne : p ≠ 0 := NeZero.ne p; omega
  have hnn : 0 ≤ z % (p : Int) := Int.emod_nonneg z (by omega)
  have hlt : z % (p : Int) < (p : Int) := Int.emod_lt_of_pos z hp_pos
  have hnat_lt : (z % (p : Int)).toNat < p := by omega
  simp only [ofInt, ofNat]
  rw [Nat.mod_eq_of_lt hnat_lt, Int.toNat_of_nonneg hnn]

theorem ofInt_zero (p : Nat) [NeZero p] : ofInt p 0 = 0 := by
  apply ext
  have hv := ofInt_val (p := p) 0
  rw [Int.zero_emod] at hv
  rw [zero_val]
  omega

theorem ofInt_add {p : Nat} [NeZero p] (a b : Int) :
    ofInt p (a + b) = ofInt p a + ofInt p b := by
  apply ext
  have hp_pos : (0 : Int) < (p : Int) := by
    have hne : p ≠ 0 := NeZero.ne p; omega
  have ha := ofInt_val (p := p) a
  have hb := ofInt_val (p := p) b
  have hab := ofInt_val (p := p) (a + b)
  have hL : (((ofInt p a + ofInt p b).val : Nat) : Int) =
            ((ofInt p a).val + (ofInt p b).val : Int) % (p : Int) := by
    rw [add_val, Int.natCast_emod, Int.natCast_add]
  rw [ha, hb, Int.add_emod_emod, Int.emod_add_emod] at hL
  omega

theorem ofInt_eq_zero_iff {p : Nat} [NeZero p] (z : Int) :
    ofInt p z = 0 ↔ (p : Int) ∣ z := by
  have hv := ofInt_val (p := p) z
  constructor
  · intro h
    have hz : (ofInt p z).val = 0 := by rw [h, zero_val]
    have hmod : z % (p : Int) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hmod
  · intro h
    have hmod : z % (p : Int) = 0 := Int.emod_eq_zero_of_dvd h
    apply ext
    rw [zero_val]
    omega

end ZMod

/-! ## 4. Integer List Sums (for Universal EGZ) -/

def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

@[simp] theorem intListSum_nil : intListSum [] = 0 := rfl
@[simp] theorem intListSum_cons (x : Int) (xs : List Int) :
    intListSum (x :: xs) = x + intListSum xs := rfl

theorem intListSum_append (xs ys : List Int) :
    intListSum (xs ++ ys) = intListSum xs + intListSum ys := by
  induction xs with
  | nil => simp [intListSum]
  | cons x xs ih => simp [intListSum, ih]; omega

theorem intListSum_flatMap {l : List β} (g : β → List γ) (f : γ → Int) :
    intListSum ((l.flatMap g).map f) = intListSum (l.map (fun x => intListSum ((g x).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.map_append, intListSum_append, intListSum_cons, ih]

theorem intListSum_map_mul_left {l : List β} (c : Int) (f : β → Int) :
    intListSum (l.map (fun x => c * f x)) = c * intListSum (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Int.mul_add]

theorem intListSum_map_congr {l : List β} {f g : β → Int} (h : ∀ x ∈ l, f x = g x) :
    intListSum (l.map f) = intListSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem ofInt_intListSum {p : Nat} [NeZero p] {l : List β} (f : β → Int) :
    ZMod.ofInt p (intListSum (l.map f)) = listSum (l.map (fun x => ZMod.ofInt p (f x))) := by
  induction l with
  | nil => exact ZMod.ofInt_zero p
  | cons x xs ih =>
    simp only [List.map_cons, intListSum_cons, listSum_cons, ZMod.ofInt_add, ih]

end PolyExt
