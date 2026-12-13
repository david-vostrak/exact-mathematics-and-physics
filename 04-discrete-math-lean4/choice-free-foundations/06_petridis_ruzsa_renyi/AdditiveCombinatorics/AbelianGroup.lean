-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  AdditiveCombinatorics/AbelianGroup.lean

  Constructive `Init`-only AbelianGroup axiomatization and finite sumset /
  difference-set / translate / iterated-sumset algebra over `FSet G`.

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/
import AdditiveCombinatorics.FinSet

namespace AddComb

/-- Constructive abelian group with decidable equality (zero Mathlib). -/
class AbelianGroup (G : Type u) where
  decEq : DecidableEq G
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero

instance instDecidableEqOfAbelianGroup {G : Type u} [AbelianGroup G] : DecidableEq G :=
  AbelianGroup.decEq

namespace AbelianGroup

variable {G : Type u} [AbelianGroup G]

def sub (a b : G) : G := add a (neg b)

theorem add_zero (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : G) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : G} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem neg_neg (a : G) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_right_neg, add_left_neg]

theorem neg_zero : neg (zero : G) = zero := by
  apply add_left_cancel (a := zero)
  rw [add_right_neg, zero_add]

theorem neg_add (a b : G) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_right_neg]
  symm
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc ..
    _ = add a (add (neg a) (add b (neg b))) := by
          congr 1
          rw [← add_assoc, add_comm b (neg a), add_assoc]
    _ = add a (add (neg a) zero) := by rw [add_right_neg]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_right_neg a

theorem neg_inj {a b : G} (h : neg a = neg b) : a = b := by
  have := congrArg neg h
  rw [neg_neg, neg_neg] at this
  exact this

theorem sub_self (a : G) : sub a a = zero := add_right_neg a

theorem sub_zero (a : G) : sub a zero = a := by
  simp [sub, neg_zero, add_zero]

theorem zero_sub (a : G) : sub zero a = neg a := by
  simp [sub, zero_add]

theorem sub_add_cancel (a b : G) : add (sub a b) b = a := by
  simp only [sub]
  rw [add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : G) : sub (add a b) b = a := by
  simp only [sub]
  rw [add_assoc, add_right_neg, add_zero]

theorem add_sub_cancel_left (a b : G) : sub (add a b) a = b := by
  rw [add_comm a b, add_sub_cancel]

theorem sub_sub_cancel (a b : G) : sub a (sub a b) = b := by
  simp only [sub, neg_add, neg_neg]
  rw [← add_assoc, add_right_neg, zero_add]

theorem neg_sub (a b : G) : neg (sub a b) = sub b a := by
  simp only [sub, neg_add, neg_neg, add_comm]

theorem sub_eq_iff_eq_add {a b c : G} : sub a b = c ↔ a = add c b := by
  constructor
  · intro h; rw [← h, sub_add_cancel]
  · intro h; rw [h, add_sub_cancel]

theorem sub_sub_sub_eq (a b c : G) : sub (sub a b) (sub a c) = sub c b := by
  simp only [sub, neg_add, neg_neg]
  calc add (add a (neg b)) (add (neg a) c)
      = add a (add (neg b) (add (neg a) c)) := add_assoc ..
    _ = add a (add (neg a) (add (neg b) c)) := by
          congr 1
          rw [← add_assoc, add_comm (neg b) (neg a), add_assoc]
    _ = add (add a (neg a)) (add (neg b) c) := (add_assoc ..).symm
    _ = add zero (add (neg b) c) := by rw [add_right_neg]
    _ = add (neg b) c := zero_add _
    _ = add c (neg b) := add_comm ..

theorem add_left_comm (a b c : G) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : G) : add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem sub_eq_sub_iff_add_eq_add {a b c d : G} :
    sub a b = sub c d ↔ add a d = add c b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x (add b d)) h
    have hL : add (sub a b) (add b d) = add a d := by
      rw [← add_assoc, sub_add_cancel]
    have hR : add (sub c d) (add b d) = add c b := by
      rw [add_comm b d, ← add_assoc, sub_add_cancel]
    rw [hL, hR] at h1
    exact h1
  · intro h
    have h1 := congrArg (fun x => sub x (add b d)) h
    have hL : sub (add a d) (add b d) = sub a b := by
      simp only [sub, neg_add]
      rw [add_assoc, add_left_comm d (neg b) (neg d), add_right_neg, add_zero]
    have hR : sub (add c b) (add b d) = sub c d := by
      simp only [sub, neg_add]
      rw [add_assoc, ← add_assoc b (neg b) (neg d), add_right_neg, zero_add]
    rw [hL, hR] at h1
    exact h1

end AbelianGroup

/-! ### Sumsets, Difference Sets, Translates, and Iterated Sumsets -/

section Sumsets

variable {G : Type u} [AbelianGroup G]

open AbelianGroup FSet

def sumset (A B : FSet G) : FSet G :=
  FSet.ofList ((FSet.product A B).elems.map (fun p => add p.1 p.2))

def diffset (A B : FSet G) : FSet G :=
  FSet.ofList ((FSet.product A B).elems.map (fun p => sub p.1 p.2))

def negset (A : FSet G) : FSet G :=
  FSet.image neg A

def translate (g : G) (A : FSet G) : FSet G :=
  FSet.image (fun a => add a g) A

def iterSumset : Nat → FSet G → FSet G
  | 0, _ => FSet.singleton zero
  | k + 1, B => sumset (iterSumset k B) B

@[simp] theorem mem_sumset {A B : FSet G} {x : G} :
    x ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, add a b = x := by
  unfold sumset
  rw [mem_ofList, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    have hmem := mem_product.mp hp
    exact ⟨a, hmem.1, b, hmem.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

@[simp] theorem mem_diffset {A B : FSet G} {x : G} :
    x ∈ diffset A B ↔ ∃ a ∈ A, ∃ b ∈ B, sub a b = x := by
  unfold diffset
  rw [mem_ofList, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    have hmem := mem_product.mp hp
    exact ⟨a, hmem.1, b, hmem.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

@[simp] theorem mem_negset {A : FSet G} {x : G} :
    x ∈ negset A ↔ ∃ a ∈ A, neg a = x :=
  mem_image

@[simp] theorem mem_translate {g : G} {A : FSet G} {x : G} :
    x ∈ translate g A ↔ ∃ a ∈ A, add a g = x :=
  mem_image

theorem card_negset (A : FSet G) : (negset A).card = A.card :=
  card_image_of_inj (fun _ _ _ _ h => neg_inj h)

theorem card_translate (g : G) (A : FSet G) : (translate g A).card = A.card :=
  card_image_of_inj (fun _ _ _ _ h => add_right_cancel h)

theorem sumset_comm_equiv (A B : FSet G) :
    ∀ x, x ∈ sumset A B ↔ x ∈ sumset B A := by
  intro x
  simp only [mem_sumset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, add_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, add_comm a b⟩

theorem card_sumset_comm (A B : FSet G) : (sumset A B).card = (sumset B A).card :=
  card_eq_card_of_equiv (sumset_comm_equiv A B)

theorem sumset_assoc_equiv (A B C : FSet G) :
    ∀ x, x ∈ sumset (sumset A B) C ↔ x ∈ sumset A (sumset B C) := by
  intro x
  simp only [mem_sumset]
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, add b c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨add a b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

theorem card_sumset_assoc (A B C : FSet G) :
    (sumset (sumset A B) C).card = (sumset A (sumset B C)).card :=
  card_eq_card_of_equiv (sumset_assoc_equiv A B C)

theorem sumset_empty_right (A : FSet G) : (sumset A FSet.empty).card = 0 := by
  have h : ∀ x, x ∈ sumset A FSet.empty ↔ x ∈ (FSet.empty : FSet G) := by
    intro x; simp
  rw [card_eq_card_of_equiv h, card_empty]

theorem sumset_empty_left (B : FSet G) : (sumset FSet.empty B).card = 0 := by
  rw [card_sumset_comm, sumset_empty_right]

theorem sumset_singleton_zero_right (A : FSet G) :
    ∀ x, x ∈ sumset A (FSet.singleton zero) ↔ x ∈ A := by
  intro x
  simp only [mem_sumset, mem_singleton]
  constructor
  · rintro ⟨a, ha, b, rfl, rfl⟩; rw [add_zero]; exact ha
  · intro hx; exact ⟨x, hx, zero, rfl, add_zero x⟩

theorem card_sumset_singleton_zero_right (A : FSet G) :
    (sumset A (FSet.singleton zero)).card = A.card :=
  card_eq_card_of_equiv (sumset_singleton_zero_right A)

theorem sumset_insert_equiv (A C : FSet G) (c : G) :
    ∀ x, x ∈ sumset A (FSet.insert c C) ↔ x ∈ FSet.union (sumset A C) (translate c A) := by
  intro x
  simp only [mem_sumset, mem_insert, mem_union, mem_translate]
  constructor
  · rintro ⟨a, ha, b, rfl | hb, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inl ⟨a, ha, b, hb, rfl⟩
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, b, Or.inr hb, rfl⟩
    · exact ⟨a, ha, c, Or.inl rfl, rfl⟩

theorem sumset_congr_left {A1 A2 B : FSet G} (h : ∀ x, x ∈ A1 ↔ x ∈ A2) :
    ∀ x, x ∈ sumset A1 B ↔ x ∈ sumset A2 B := by
  intro x
  simp only [mem_sumset, h]

theorem card_sumset_congr_left {A1 A2 B : FSet G} (h : ∀ x, x ∈ A1 ↔ x ∈ A2) :
    (sumset A1 B).card = (sumset A2 B).card :=
  card_eq_card_of_equiv (sumset_congr_left h)

theorem diffset_negset_left_equiv (A B : FSet G) :
    ∀ x, x ∈ diffset (negset A) B ↔ x ∈ negset (sumset A B) := by
  intro x
  simp only [mem_diffset, mem_negset, mem_sumset]
  constructor
  · rintro ⟨na, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨add a b, ⟨a, ha, b, hb, rfl⟩, by simp [sub, neg_add]⟩
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨neg a, ⟨a, ha, rfl⟩, b, hb, by simp [sub, neg_add]⟩

theorem card_diffset_negset_left (A B : FSet G) :
    (diffset (negset A) B).card = (sumset A B).card := by
  rw [card_eq_card_of_equiv (diffset_negset_left_equiv A B), card_negset]

theorem card_le_sumset_of_nonempty {A B : FSet G} (hA : A.card > 0) :
    B.card ≤ (sumset A B).card := by
  cases hE : A.elems with
  | nil => simp [card, hE] at hA
  | cons a0 _ =>
    have ha0 : a0 ∈ A := by simp [mem_iff, hE]
    calc B.card
        = (translate a0 B).card := (card_translate a0 B).symm
      _ ≤ (sumset A B).card := by
            apply card_le_card_of_subset
            intro x hx
            rcases mem_translate.mp hx with ⟨b, hb, rfl⟩
            exact mem_sumset.mpr ⟨a0, ha0, b, hb, add_comm a0 b⟩

end Sumsets

end AddComb
