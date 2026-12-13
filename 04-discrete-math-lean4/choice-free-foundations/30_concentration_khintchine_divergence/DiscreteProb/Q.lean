/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  DiscreteProb/Q.lean
  Choice-free exact rational numbers Q (constructed via Quotient of Int × Nat+)
  and finite summation / Cauchy-Schwarz / Titu's Lemma toolkit over Init-only Lean 4.
-/

namespace DiscreteProb

/-- Pre-rational pair (num, den) with den > 0. -/
structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def equiv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem den_int_pos (a : PreQ) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.den_pos

instance (a b : PreQ) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def le (a b : PreQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : PreQ) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

theorem den_int_ne_zero (a : PreQ) : (a.den : Int) ≠ 0 :=
  Int.ne_of_gt (den_int_pos a)

theorem equiv_refl (a : PreQ) : equiv a a := rfl

theorem equiv_symm {a b : PreQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : PreQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := den_int_ne_zero b
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

instance setoid : Setoid PreQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (z : Int) : PreQ := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : PreQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def add (a b : PreQ) : PreQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreQ) : PreQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PreQ) : PreQ :=
  if h : a.num = 0 then
    ofNat 0
  else if a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def abs (a : PreQ) : PreQ :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

theorem add_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  calc
    (a₁.num * ↑b₁.den + b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) +
          (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by
            rw [Int.add_mul]
            have h1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) =
                a₁.num * ↑a₂.den * (↑b₁.den * ↑b₂.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (↑b₁.den) (↑a₂.den)]
            have h2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) =
                b₁.num * ↑b₂.den * (↑a₁.den * ↑a₂.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (↑a₂.den) (↑b₂.den),
                  Int.mul_left_comm (↑a₁.den) (↑b₂.den)]
            rw [h1, h2]
    _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) +
        (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [ha, hb]
    _ = (a₂.num * ↑b₂.den + b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by
            rw [Int.add_mul]
            have h1 : a₂.num * ↑a₁.den * (↑b₁.den * ↑b₂.den) =
                a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (↑b₁.den) (↑b₂.den),
                  Int.mul_left_comm (↑a₁.den) (↑b₂.den)]
            have h2 : b₂.num * ↑b₁.den * (↑a₁.den * ↑a₂.den) =
                b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (↑a₁.den) (↑a₂.den),
                  Int.mul_left_comm (↑b₁.den) (↑a₂.den), Int.mul_comm (↑b₁.den) (↑a₁.den)]
            rw [h1, h2]

theorem neg_wd {a₁ a₂ : PreQ} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := by
  unfold equiv neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  calc
    a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b₁.num (↑a₂.den)]
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (↑a₁.den) b₂.num]

theorem num_eq_zero_iff {a b : PreQ} (h : equiv a b) : a.num = 0 ↔ b.num = 0 := by
  unfold equiv at h
  constructor
  · intro ha
    rw [ha, Int.zero_mul] at h
    rcases Int.mul_eq_zero.mp h.symm with hb | hd
    · exact hb
    · exact absurd hd (den_int_ne_zero a)
  · intro hb
    rw [hb, Int.zero_mul] at h
    rcases Int.mul_eq_zero.mp h with ha | hd
    · exact ha
    · exact absurd hd (den_int_ne_zero b)

theorem num_lt_zero_iff {a b : PreQ} (h : equiv a b) : a.num < 0 ↔ b.num < 0 := by
  unfold equiv at h
  have hda : (0 : Int) < ↑a.den := den_int_pos a
  have hdb : (0 : Int) < ↑b.den := den_int_pos b
  constructor
  · intro ha
    have h1 : a.num * ↑b.den < 0 := Int.mul_neg_of_neg_of_pos ha hdb
    rw [h] at h1
    by_cases hb : b.num < 0
    · exact hb
    · have hb0 : 0 ≤ b.num := Int.not_lt.mp hb
      have h2 : 0 ≤ b.num * ↑a.den := Int.mul_nonneg hb0 (Int.le_of_lt hda)
      exact absurd (Int.lt_of_le_of_lt h2 h1) (Int.lt_irrefl 0)
  · intro hb
    have h1 : b.num * ↑a.den < 0 := Int.mul_neg_of_neg_of_pos hb hda
    rw [← h] at h1
    by_cases ha : a.num < 0
    · exact ha
    · have ha0 : 0 ≤ a.num := Int.not_lt.mp ha
      have h2 : 0 ≤ a.num * ↑b.den := Int.mul_nonneg ha0 (Int.le_of_lt hdb)
      exact absurd (Int.lt_of_le_of_lt h2 h1) (Int.lt_irrefl 0)

theorem inv_wd {a b : PreQ} (h : equiv a b) : equiv (inv a) (inv b) := by
  unfold inv
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := (num_eq_zero_iff h).mp ha0
    simp [ha0, hb0, equiv_refl]
  · have hb0 : b.num ≠ 0 := fun hb => ha0 ((num_eq_zero_iff h).mpr hb)
    by_cases han : a.num < 0
    · have hbn : b.num < 0 := (num_lt_zero_iff h).mp han
      simp only [ha0, hb0, han, hbn, dite_false, ite_true]
      unfold equiv at *
      have ha_abs : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt han)
      have hb_abs : (b.num.natAbs : Int) = -b.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hbn)
      rw [ha_abs, hb_abs, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (↑a.den) b.num,
          Int.mul_comm (↑b.den) a.num, h]
    · have hbn : ¬ b.num < 0 := fun hbn => han ((num_lt_zero_iff h).mpr hbn)
      simp only [ha0, hb0, han, hbn, dite_false, ite_false]
      unfold equiv at *
      have ha_abs : (a.num.natAbs : Int) = a.num := Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp han)
      have hb_abs : (b.num.natAbs : Int) = b.num := Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hbn)
      rw [ha_abs, hb_abs, Int.mul_comm (↑a.den) b.num, Int.mul_comm (↑b.den) a.num, h]

theorem abs_wd {a b : PreQ} (h : equiv a b) : equiv (abs a) (abs b) := by
  unfold equiv abs at *
  by_cases han : a.num < 0
  · have hbn : b.num < 0 := (num_lt_zero_iff h).mp han
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt han),
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hbn),
        Int.neg_mul, Int.neg_mul, h]
  · have hbn : ¬ b.num < 0 := fun hbn => han ((num_lt_zero_iff h).mpr hbn)
    rw [Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp han),
        Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hbn), h]

theorem le_wd_aux {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂)
    (hle : le a₁ b₁) : le a₂ b₂ := by
  unfold equiv le at *
  have h1 : (0 : Int) < ↑a₁.den * ↑b₁.den := Int.mul_pos (den_int_pos a₁) (den_int_pos b₁)
  have h2 : (0 : Int) < ↑a₂.den * ↑b₂.den := Int.mul_pos (den_int_pos a₂) (den_int_pos b₂)
  have hmul : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) ≤ b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt h2)
  have hl : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
    calc
      a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
          = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (↑b₁.den) (↑a₂.den)]
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (↑b₁.den) (↑b₂.den),
                  Int.mul_left_comm (↑a₁.den) (↑b₂.den)]
  have hr : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
    calc
      b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
          = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (↑a₂.den) (↑b₂.den),
                  Int.mul_left_comm (↑a₁.den) (↑b₂.den)]
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (↑a₁.den) (↑a₂.den),
                  Int.mul_left_comm (↑b₁.den) (↑a₂.den), Int.mul_comm (↑b₁.den) (↑a₁.den)]
  rw [hl, hr] at hmul
  exact Int.le_of_mul_le_mul_right hmul h1

theorem le_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ = le a₂ b₂ :=
  propext ⟨le_wd_aux ha hb, le_wd_aux (equiv_symm ha) (equiv_symm hb)⟩

end PreQ

/-- Choice-free exact rational numbers. -/
def Q : Type := Quotient PreQ.setoid

namespace Q

def mk (p : PreQ) : Q := Quotient.mk PreQ.setoid p
def ofInt (z : Int) : Q := mk (PreQ.ofInt z)
def ofNat (n : Nat) : Q := mk (PreQ.ofNat n)

instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (PreQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.neg a))
    (fun _ _ ha => Quotient.sound (PreQ.neg_wd ha))

def sub (x y : Q) : Q := add x (neg y)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (PreQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_wd ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.inv a))
    (fun _ _ ha => Quotient.sound (PreQ.inv_wd ha))

def div (x y : Q) : Q := mul x (inv y)

def abs : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.abs a))
    (fun _ _ ha => Quotient.sound (PreQ.abs_wd ha))

def le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => PreQ.le_wd ha hb)

def lt (x y : Q) : Prop := le x y ∧ ¬ le y x

def pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => mul (pow x n) x

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : Pow Q Nat := ⟨pow⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

def beq : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (PreQ.equiv a b))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      have hiff : PreQ.equiv a₁ b₁ ↔ PreQ.equiv a₂ b₂ :=
        ⟨fun h => PreQ.equiv_trans (PreQ.equiv_symm ha) (PreQ.equiv_trans h hb),
         fun h => PreQ.equiv_trans ha (PreQ.equiv_trans h (PreQ.equiv_symm hb))⟩
      by_cases h : PreQ.equiv a₁ b₁
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h])

def ble : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (PreQ.le a b))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      have hiff : PreQ.le a₁ b₁ ↔ PreQ.le a₂ b₂ :=
        ⟨PreQ.le_wd_aux ha hb, PreQ.le_wd_aux (PreQ.equiv_symm ha) (PreQ.equiv_symm hb)⟩
      by_cases h : PreQ.le a₁ b₁
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h])

theorem beq_eq_true_iff (x y : Q) : beq x y = true ↔ x = y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change decide (PreQ.equiv a b) = true ↔ mk a = mk b
  rw [decide_eq_true_eq]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

theorem ble_eq_true_iff (x y : Q) : ble x y = true ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change decide (PreQ.le a b) = true ↔ PreQ.le a b
  exact decide_eq_true_iff

instance : DecidableEq Q :=
  fun x y => decidable_of_iff (beq x y = true) (beq_eq_true_iff x y)

instance : DecidableRel (α := Q) (· ≤ ·) :=
  fun x y => decidable_of_iff (ble x y = true) (ble_eq_true_iff x y)

instance : DecidableRel (α := Q) (· < ·) :=
  fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-! ### Ring Axioms -/

theorem add_comm (x y : Q) : x + y = y + x := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change (a.num * ↑b.den + b.num * ↑a.den) * ↑(b.den * a.den) =
         (b.num * ↑a.den + a.num * ↑b.den) * ↑(a.den * b.den)
  rw [Int.add_comm (a.num * ↑b.den), Nat.mul_comm b.den a.den]

theorem add_assoc (x y z : Q) : x + y + z = x + (y + z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change ((a.num * ↑b.den + b.num * ↑a.den) * ↑c.den + c.num * ↑(a.den * b.den)) *
           ↑(a.den * (b.den * c.den)) =
         (a.num * ↑(b.den * c.den) + (b.num * ↑c.den + c.num * ↑b.den) * ↑a.den) *
           ↑(a.den * b.den * c.den)
  rw [Nat.mul_assoc a.den b.den c.den]
  congr 1
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  rw [Int.add_assoc]
  congr 1
  congr 1
  · rw [Int.mul_comm (↑a.den) (↑c.den)]
  · rw [Int.mul_comm (↑a.den) (↑b.den)]

theorem zero_add (x : Q) : (0 : Q) + x = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change ((0 : Int) * ↑a.den + a.num * (1 : Int)) * ↑a.den = a.num * ↑(1 * a.den)
  simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem add_zero (x : Q) : x + (0 : Q) = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + -x = 0 := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (a.num * ↑a.den + -a.num * ↑a.den) * (1 : Int) = (0 : Int) * ↑(a.den * a.den)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem neg_add_cancel (x : Q) : -x + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : Q) : x - y = x + -y := rfl

theorem sub_self (x : Q) : x - x = 0 := add_neg_cancel x

theorem sub_zero (x : Q) : x - 0 = x := by
  rw [sub_eq_add_neg]
  have h0 : -(0 : Q) = 0 := by
    apply Quotient.sound
    change -(0 : Int) * (1 : Int) = (0 : Int) * (1 : Int)
    rfl
  rw [h0, add_zero]

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound
  change -(0 : Int) * (1 : Int) = (0 : Int) * (1 : Int)
  rfl

theorem zero_sub (x : Q) : (0 : Q) - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : Q) : -(-x) = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change -(-a.num) * ↑a.den = a.num * ↑a.den
  rw [Int.neg_neg]

theorem neg_add (x y : Q) : -(x + y) = -x + -y := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change -(a.num * ↑b.den + b.num * ↑a.den) * ↑(a.den * b.den) =
         (-a.num * ↑b.den + -b.num * ↑a.den) * ↑(a.den * b.den)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem neg_sub (x y : Q) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem add_sub_cancel (x y : Q) : x + y - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (x y : Q) : x - y + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_left_cancel {x y z : Q} (h : x + y = x + z) : y = z := by
  have := congrArg (fun t => -x + t) h
  simpa only [← add_assoc, neg_add_cancel, zero_add] using this

theorem add_right_cancel {x y z : Q} (h : x + z = y + z) : x = y := by
  rw [add_comm x z, add_comm y z] at h
  exact add_left_cancel h

theorem mul_comm (x y : Q) : x * y = y * x := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change a.num * b.num * ↑(b.den * a.den) = b.num * a.num * ↑(a.den * b.den)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_assoc (x y z : Q) : x * y * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change a.num * b.num * c.num * ↑(a.den * (b.den * c.den)) =
         a.num * (b.num * c.num) * ↑(a.den * b.den * c.den)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem one_mul (x : Q) : (1 : Q) * x = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (1 : Int) * a.num * ↑a.den = a.num * ↑(1 * a.den)
  simp [Int.one_mul, Nat.one_mul]

theorem mul_one (x : Q) : x * (1 : Q) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : (0 : Q) * x = 0 := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (0 : Int) * a.num * (1 : Int) = (0 : Int) * ↑(1 * a.den)
  simp [Int.zero_mul]

theorem mul_zero (x : Q) : x * (0 : Q) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change a.num * (b.num * ↑c.den + c.num * ↑b.den) * ↑(a.den * b.den * (a.den * c.den)) =
         (a.num * b.num * ↑(a.den * c.den) + a.num * c.num * ↑(a.den * b.den)) *
           ↑(a.den * (b.den * c.den))
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1
  · simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm (↑c.den) (↑a.den), Int.mul_left_comm (↑c.den) (↑b.den)]
    congr 1
    rw [Int.mul_left_comm (↑a.den) (↑b.den), Int.mul_left_comm (↑b.den) (↑c.den)]
  · simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm (↑b.den) (↑a.den)]
    congr 1
    rw [Int.mul_left_comm (↑b.den) (↑b.den)]
    congr 1
    rw [Int.mul_left_comm (↑b.den) (↑a.den)]

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  change (-a.num) * b.num * ↑(a.den * b.den) = -(a.num * b.num) * ↑(a.den * b.den)
  rw [Int.neg_mul]

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (x y : Q) : (-x) * (-y) = x * y := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

/-! ### Field Axioms -/

theorem one_ne_zero : (1 : Q) ≠ (0 : Q) := by
  intro h
  have he := Quotient.exact h
  change (1 : Int) * (1 : Int) = (0 : Int) * (1 : Int) at he
  exact absurd he (by decide)

theorem inv_zero : inv (0 : Q) = 0 := by
  apply Quotient.sound
  change PreQ.equiv (PreQ.inv (PreQ.ofNat 0)) (PreQ.ofNat 0)
  simp [PreQ.inv, PreQ.ofNat, PreQ.equiv_refl]

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have hnum : a.num ≠ 0 := by
    intro h0
    apply ha
    apply Quotient.sound
    change a.num * (1 : Int) = (0 : Int) * ↑a.den
    rw [h0, Int.zero_mul, Int.zero_mul]
  apply Quotient.sound
  change PreQ.equiv (PreQ.mul a (PreQ.inv a)) (PreQ.ofNat 1)
  unfold PreQ.inv PreQ.mul PreQ.ofNat PreQ.equiv
  by_cases hneg : a.num < 0
  · simp only [hnum, hneg, dite_false, ite_true, Int.natCast_mul]
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg), Int.mul_neg, Int.mul_neg,
        Int.mul_comm a.num (↑a.den)]
    simp [Int.mul_one, Int.one_mul]
  · simp only [hnum, hneg, dite_false, ite_false, Int.natCast_mul]
    rw [Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hneg), Int.mul_comm a.num (↑a.den)]
    simp [Int.mul_one, Int.one_mul]

theorem inv_mul_cancel {x : Q} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_eq_mul_inv (x y : Q) : x / y = x * inv y := rfl

theorem div_zero (x : Q) : x / 0 = 0 := by
  rw [div_eq_mul_inv, inv_zero, mul_zero]

theorem zero_div (x : Q) : (0 : Q) / x = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem inv_one : inv (1 : Q) = 1 := by
  have h := mul_inv_cancel one_ne_zero
  rwa [one_mul] at h

theorem div_one (x : Q) : x / 1 = x := by
  rw [div_eq_mul_inv, inv_one, mul_one]

theorem div_self {x : Q} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem div_mul_cancel₀ (x : Q) {y : Q} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel_right₀ (x : Q) {y : Q} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hy, mul_one]

theorem mul_div_cancel_left₀ {x : Q} (y : Q) (hx : x ≠ 0) : (x * y) / x = y := by
  rw [mul_comm, mul_div_cancel_right₀ y hx]

theorem mul_div_assoc (x y z : Q) : x * (y / z) = (x * y) / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_mul_eq_mul_div (x y z : Q) : (x / y) * z = (x * z) / y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv y) z, ← mul_assoc]

theorem mul_eq_zero {x y : Q} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      calc
        y = 1 * y := (one_mul y).symm
        _ = (inv x * x) * y := by rw [inv_mul_cancel hx]
        _ = inv x * (x * y) := mul_assoc _ _ _
        _ = inv x * 0 := by rw [h]
        _ = 0 := mul_zero _
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

theorem inv_mul_rev (x y : Q) : inv (x * y) = inv y * inv x := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, inv_zero, mul_zero]
  · by_cases hy : y = 0
    · rw [hy, mul_zero, inv_zero, zero_mul]
    · have hxy : x * y ≠ 0 := fun h => by
        rcases mul_eq_zero.mp h with h1 | h2
        · exact hx h1
        · exact hy h2
      calc
        inv (x * y) = inv (x * y) * 1 := (mul_one _).symm
        _ = inv (x * y) * ((x * y) * (inv y * inv x)) := by
              rw [mul_assoc x y, ← mul_assoc y (inv y), mul_inv_cancel hy, one_mul, mul_inv_cancel hx]
        _ = (inv (x * y) * (x * y)) * (inv y * inv x) := (mul_assoc _ _ _).symm
        _ = 1 * (inv y * inv x) := by rw [inv_mul_cancel hxy]
        _ = inv y * inv x := one_mul _

theorem div_mul_div_comm (a b c d : Q) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev, mul_comm (inv d) (inv b)]
  rw [mul_assoc, ← mul_assoc (inv b) c, mul_comm (inv b) c, mul_assoc c, ← mul_assoc]

theorem div_div (a b c : Q) : (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, inv_mul_rev, mul_comm (inv c)]

theorem add_div (a b c : Q) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem sub_div (a b c : Q) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem neg_div (a b : Q) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem div_add_div (a b : Q) {c d : Q} (hc : c ≠ 0) (hd : d ≠ 0) :
    a / c + b / d = (a * d + b * c) / (c * d) := by
  rw [add_div]
  have h1 : (a * d) / (c * d) = a / c := by
    rw [← div_mul_div_comm, div_self hd, mul_one]
  have h2 : (b * c) / (c * d) = b / d := by
    rw [mul_comm c d, ← div_mul_div_comm, div_self hc, mul_one]
  rw [h1, h2]

theorem mul_left_cancel₀ {a b c : Q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have := congrArg (fun t => inv a * t) h
  simpa only [← mul_assoc, inv_mul_cancel ha, one_mul] using this

theorem mul_right_cancel₀ {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel₀ hc h

/-! ### Order Axioms -/

theorem le_refl (x : Q) : x ≤ x := by
  refine Quotient.inductionOn x (fun a => ?_)
  exact Int.le_refl _

theorem le_trans {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) hxy hyz
  change a.num * ↑b.den ≤ b.num * ↑a.den at h1
  change b.num * ↑c.den ≤ c.num * ↑b.den at h2
  change a.num * ↑c.den ≤ c.num * ↑a.den
  have hdb : (0 : Int) < ↑b.den := PreQ.den_int_pos b
  have hda : (0 : Int) < ↑a.den := PreQ.den_int_pos a
  have hdc : (0 : Int) < ↑c.den := PreQ.den_int_pos c
  have m1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdc)
  have m2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have eq1 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by
    rw [Int.mul_assoc, Int.mul_comm (↑a.den) (↑c.den), ← Int.mul_assoc]
  rw [eq1] at m1
  have m3 := Int.le_trans m1 m2
  have eqL : a.num * ↑b.den * ↑c.den = a.num * ↑c.den * ↑b.den := by
    rw [Int.mul_assoc, Int.mul_comm (↑b.den) (↑c.den), ← Int.mul_assoc]
  have eqR : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by
    rw [Int.mul_assoc, Int.mul_comm (↑b.den) (↑a.den), ← Int.mul_assoc]
  rw [eqL, eqR] at m3
  exact Int.le_of_mul_le_mul_right m3 hdb

theorem le_antisymm {x y : Q} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => Quotient.sound ?_) hxy hyx
  exact Int.le_antisymm h1 h2

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  exact Int.le_total (a.num * ↑b.den) (b.num * ↑a.den)

theorem lt_iff_le_not_le (x y : Q) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := Iff.rfl

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := h.1

theorem ne_of_lt {x y : Q} (h : x < y) : x ≠ y := by
  intro heq
  rw [heq] at h
  exact h.2 (le_refl y)

theorem ne_of_gt {x y : Q} (h : y < x) : x ≠ y := (ne_of_lt h).symm

theorem lt_irrefl (x : Q) : ¬ x < x := fun h => h.2 (le_refl x)

theorem not_le {x y : Q} : ¬ x ≤ y ↔ y < x := by
  constructor
  · intro h
    rcases le_total x y with h1 | h2
    · exact absurd h1 h
    · exact ⟨h2, h⟩
  · exact fun h => h.2

theorem not_lt {x y : Q} : ¬ x < y ↔ y ≤ x := by
  constructor
  · intro h
    rcases le_total y x with h1 | h2
    · exact h1
    · by_cases h3 : y ≤ x
      · exact h3
      · exact absurd ⟨h2, h3⟩ h
  · intro h hlt
    exact hlt.2 h

theorem le_or_gt (x y : Q) : x ≤ y ∨ y < x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · exact Or.inr (not_le.mp h)

theorem lt_or_ge (x y : Q) : x < y ∨ y ≤ x := (le_or_gt y x).symm

theorem lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun hzx => h1.2 (le_trans h2 hzx)⟩

theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun hzx => h2.2 (le_trans hzx h1)⟩

theorem lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

theorem eq_or_lt_of_le {x y : Q} (h : x ≤ y) : x = y ∨ x < y := by
  by_cases hyx : y ≤ x
  · exact Or.inl (le_antisymm h hyx)
  · exact Or.inr ⟨h, hyx⟩

theorem lt_of_le_of_ne {x y : Q} (h : x ≤ y) (hne : x ≠ y) : x < y := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact absurd rfl hne
  · exact hlt

theorem add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z := by
  refine Quotient.inductionOn₃ x y z (fun a b c hab => ?_) h
  change a.num * ↑b.den ≤ b.num * ↑a.den at hab
  change (a.num * ↑c.den + c.num * ↑a.den) * ↑(b.den * c.den) ≤
         (b.num * ↑c.den + c.num * ↑b.den) * ↑(a.den * c.den)
  simp only [Int.natCast_mul, Int.add_mul]
  have hcc : (0 : Int) ≤ ↑c.den * ↑c.den :=
    Int.mul_nonneg (Int.le_of_lt (PreQ.den_int_pos c)) (Int.le_of_lt (PreQ.den_int_pos c))
  have h1 : a.num * ↑b.den * (↑c.den * ↑c.den) ≤ b.num * ↑a.den * (↑c.den * ↑c.den) :=
    Int.mul_le_mul_of_nonneg_right hab hcc
  have eqL : a.num * ↑c.den * (↑b.den * ↑c.den) = a.num * ↑b.den * (↑c.den * ↑c.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (↑c.den) (↑b.den)]
  have eqR : b.num * ↑c.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑c.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (↑c.den) (↑a.den)]
  have eqM : c.num * ↑a.den * (↑b.den * ↑c.den) = c.num * ↑b.den * (↑a.den * ↑c.den) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (↑a.den) (↑b.den)]
  rw [eqL, eqR, eqM]
  exact Int.add_le_add_right h1 _

theorem add_le_add_left {x y : Q} (h : x ≤ y) (z : Q) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]
  exact add_le_add_right h z

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {x y : Q} (h : x < y) (z : Q) : x + z < y + z := by
  refine ⟨add_le_add_right h.1 z, fun hle => h.2 ?_⟩
  have := add_le_add_right hle (-z)
  rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this

theorem add_lt_add_left {x y : Q} (h : x < y) (z : Q) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]
  exact add_lt_add_right h z

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have := add_le_add hx hy
  rwa [zero_add] at this

theorem add_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  have := add_lt_add hx hy
  rwa [zero_add] at this

theorem add_pos_of_pos_of_nonneg {x y : Q} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have h1 := add_lt_add_right hx y
  rw [zero_add] at h1
  exact lt_of_le_of_lt hy h1

theorem add_pos_of_nonneg_of_pos {x y : Q} (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hy hx

theorem le_add_of_nonneg_right {x y : Q} (hy : 0 ≤ y) : x ≤ x + y := by
  have := add_le_add_left hy x
  rwa [add_zero] at this

theorem le_add_of_nonneg_left {x y : Q} (hx : 0 ≤ x) : y ≤ x + y := by
  rw [add_comm]
  exact le_add_of_nonneg_right hx

theorem sub_nonneg {x y : Q} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := add_le_add_right h y
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := add_le_add_right h (-y)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem sub_pos {x y : Q} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    have := add_lt_add_right h y
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := add_lt_add_right h (-y)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem sub_le_sub_right {x y : Q} (h : x ≤ y) (z : Q) : x - z ≤ y - z :=
  add_le_add_right h (-z)

theorem neg_le_neg {x y : Q} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right h (-x + -y)
  have eqL : x + (-x + -y) = -y := by rw [← add_assoc, add_neg_cancel, zero_add]
  have eqR : y + (-x + -y) = -x := by
    rw [add_comm (-x) (-y), ← add_assoc, add_neg_cancel, zero_add]
  rwa [eqL, eqR] at h1

theorem neg_nonneg {x : Q} : 0 ≤ -x ↔ x ≤ 0 := by
  constructor
  · intro h
    have := neg_le_neg h
    rwa [neg_neg, neg_zero] at this
  · intro h
    have := neg_le_neg h
    rwa [neg_zero] at this

theorem neg_nonpos {x : Q} : -x ≤ 0 ↔ 0 ≤ x := by
  constructor
  · intro h
    have := neg_le_neg h
    rwa [neg_neg, neg_zero] at this
  · intro h
    have := neg_le_neg h
    rwa [neg_zero] at this

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  change (0 : Int) * ↑a.den ≤ a.num * (1 : Int) at ha
  change (0 : Int) * ↑b.den ≤ b.num * (1 : Int) at hb
  change (0 : Int) * ↑(a.den * b.den) ≤ a.num * b.num * (1 : Int)
  simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, fun hle => ?_⟩
  have h0 : x * y = 0 := le_antisymm hle (mul_nonneg hx.1 hy.1)
  rcases mul_eq_zero.mp h0 with hx0 | hy0
  · exact ne_of_gt hx hx0
  · exact ne_of_gt hy hy0

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr h
  have h2 : 0 ≤ c * (b - a) := mul_nonneg hc h1
  rw [mul_sub] at h2
  exact sub_nonneg.mp h2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < b - a := sub_pos.mpr h
  have h2 : 0 < c * (b - a) := mul_pos hc h1
  rw [mul_sub] at h2
  exact sub_pos.mp h2

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {x : Q} (hx : 0 < x) : 0 < inv x := by
  rcases lt_or_ge (0 : Q) (inv x) with h | h
  · exact h
  · have h1 : x * inv x ≤ x * 0 := mul_le_mul_of_nonneg_left h hx.1
    rw [mul_inv_cancel (ne_of_gt hx), mul_zero] at h1
    have h01 : (0 : Q) < 1 := by
      refine ⟨?_, ?_⟩
      · change (0 : Int) * (1 : Int) ≤ (1 : Int) * (1 : Int); decide
      · intro hge; change (1 : Int) * (1 : Int) ≤ (0 : Int) * (1 : Int) at hge; exact absurd hge (by decide)
    exact absurd h1 h01.2

theorem zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * (1 : Int) ≤ (1 : Int) * (1 : Int); decide
  · intro h; change (1 : Int) * (1 : Int) ≤ (0 : Int) * (1 : Int) at h; exact absurd h (by decide)

theorem zero_le_one : (0 : Q) ≤ 1 := le_of_lt zero_lt_one

theorem inv_nonneg {x : Q} (hx : 0 ≤ x) : 0 ≤ inv x := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, inv_zero]; exact le_refl 0
  · exact le_of_lt (inv_pos hpos)

theorem div_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x / y :=
  mul_nonneg hx (inv_nonneg hy)

theorem le_of_mul_le_mul_left {a b c : Q} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul, one_mul] at h1

theorem le_of_mul_le_mul_right {a b c : Q} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact le_of_mul_le_mul_left h hc

theorem div_le_iff₀ {a b c : Q} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at this

theorem le_div_iff₀ {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at this

theorem div_lt_iff₀ {a b c : Q} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hc
    rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hc)
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at this

theorem lt_div_iff₀ {a b c : Q} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hc
    rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hc)
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at this

theorem div_le_div_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem inv_le_inv_of_le {a b : Q} (ha : 0 < a) (h : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha h
  have h1 : inv b * a ≤ inv b * b := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hb))
  rw [inv_mul_cancel (ne_of_gt hb)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos ha))
  rwa [mul_assoc, mul_inv_cancel (ne_of_gt ha), mul_one, one_mul] at h2

theorem div_le_div_of_nonneg_left {a b c : Q} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b :=
  mul_le_mul_of_nonneg_left (inv_le_inv_of_le hb hbc) ha

/-! ### Nat Embedding & Powers -/

theorem ofNat_zero : ofNat 0 = (0 : Q) := rfl
theorem ofNat_one : ofNat 1 = (1 : Q) := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  change (↑(m + n) : Int) * (1 * 1) = (↑m * 1 + ↑n * 1) * 1
  simp [Int.natCast_add]

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := ofNat_add n 1

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  change (↑(m * n) : Int) * (1 * 1) = (↑m * ↑n) * 1
  simp [Int.natCast_mul]

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := by
  change (0 : Int) * 1 ≤ (↑n : Int) * 1
  simp

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n := by
  refine ⟨ofNat_nonneg n, fun h => ?_⟩
  change (↑n : Int) * 1 ≤ (0 : Int) * 1 at h
  simp only [Int.mul_one] at h
  have : n ≤ 0 := Int.ofNat_le.mp h
  exact Nat.not_lt.mpr this hn

theorem ofNat_le_ofNat {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  change (↑m : Int) * 1 ≤ (↑n : Int) * 1 ↔ m ≤ n
  simp [Int.ofNat_le]

theorem two_eq_one_add_one : (2 : Q) = 1 + 1 := ofNat_add 1 1

theorem two_pos : (0 : Q) < 2 := ofNat_pos (by decide)

theorem two_ne_zero : (2 : Q) ≠ 0 := ne_of_gt two_pos

theorem pow_zero (x : Q) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : Q) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : Q) : x ^ (1 : Nat) = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (x : Q) : x ^ (2 : Nat) = x * x := by rw [pow_succ, pow_one]

theorem pow_add (x : Q) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (x : Q) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem mul_pow (x y : Q) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, mul_assoc,
          ← mul_assoc (y ^ k) x, mul_comm (y ^ k) x, mul_assoc x]

theorem div_pow (x y : Q) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, div_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, div_mul_div_comm]

theorem one_pow (n : Nat) : (1 : Q) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem zero_pow {n : Nat} (hn : n ≠ 0) : (0 : Q) ^ n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k => rw [pow_succ, mul_zero]

theorem ofNat_pow (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, ofNat_mul, pow_succ, ih]

theorem pow_nonneg {x : Q} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact zero_le_one
  | succ k ih => rw [pow_succ]; exact mul_nonneg ih hx

theorem pow_pos {x : Q} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => rw [pow_succ]; exact mul_pos ih hx

theorem pow_le_pow_left {x y : Q} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih h hx (pow_nonneg (le_trans hx h) k)

theorem sq_nonneg (x : Q) : 0 ≤ x ^ 2 := by
  rw [pow_two]
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -x := neg_nonneg.mpr h
    have := mul_nonneg hn hn
    rwa [neg_mul_neg] at this

theorem even_pow_nonneg (x : Q) (k : Nat) : 0 ≤ x ^ (2 * k) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg x) k

theorem sq_eq_zero_iff {x : Q} : x ^ 2 = 0 ↔ x = 0 := by
  rw [pow_two, mul_eq_zero]
  exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

theorem sq_neg (x : Q) : (-x) ^ 2 = x ^ 2 := by
  rw [pow_two, pow_two, neg_mul_neg]

theorem add_sq (x y : Q) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  rw [pow_two, pow_two, pow_two, left_distrib, right_distrib, right_distrib,
      two_eq_one_add_one, right_distrib, one_mul, right_distrib, mul_comm y x]
  rw [add_assoc, ← add_assoc (x * y), ← add_assoc]

theorem sub_sq (x y : Q) : (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by
  rw [sub_eq_add_neg, add_sq, sq_neg, mul_neg, ← sub_eq_add_neg]

theorem two_mul_le_add_sq (x y : Q) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  rw [sub_sq] at h
  have h1 := add_le_add_right h (2 * x * y)
  rw [zero_add] at h1
  have h2 : x ^ 2 - 2 * x * y + y ^ 2 + 2 * x * y = x ^ 2 + y ^ 2 := by
    rw [add_comm (x ^ 2 - 2 * x * y) (y ^ 2), add_assoc, sub_add_cancel, add_comm]
  rwa [h2] at h1

/-! ### Absolute Value Lemmas -/

theorem abs_nonneg (x : Q) : 0 ≤ abs x := by
  refine Quotient.inductionOn x (fun a => ?_)
  change (0 : Int) * ↑a.den ≤ (a.num.natAbs : Int) * (1 : Int)
  simp

theorem abs_of_nonneg {x : Q} (hx : 0 ≤ x) : abs x = x := by
  refine Quotient.inductionOn x (fun a ha => Quotient.sound ?_) hx
  change (0 : Int) * ↑a.den ≤ a.num * 1 at ha
  simp only [Int.zero_mul, Int.mul_one] at ha
  change (a.num.natAbs : Int) * ↑a.den = a.num * ↑a.den
  rw [Int.ofNat_natAbs_of_nonneg ha]

theorem abs_of_nonpos {x : Q} (hx : x ≤ 0) : abs x = -x := by
  refine Quotient.inductionOn x (fun a ha => Quotient.sound ?_) hx
  change a.num * 1 ≤ (0 : Int) * ↑a.den at ha
  simp only [Int.zero_mul, Int.mul_one] at ha
  change (a.num.natAbs : Int) * ↑a.den = (-a.num) * ↑a.den
  rw [Int.ofNat_natAbs_of_nonpos ha]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_neg (x : Q) : abs (-x) = abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonpos (neg_nonpos.mpr h), neg_neg]
  · rw [abs_of_nonpos h, abs_of_nonneg (neg_nonneg.mpr h)]

theorem le_abs_self (x : Q) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · rw [abs_of_nonpos h]; exact le_trans h (neg_nonneg.mpr h)

theorem neg_le_abs (x : Q) : -x ≤ abs x := by
  rw [← abs_neg x]; exact le_abs_self (-x)

theorem abs_le {x y : Q} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      have := neg_le_neg h1
      rwa [neg_neg] at this

theorem abs_add_le (x y : Q) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le.mpr
  refine ⟨?_, add_le_add (le_abs_self x) (le_abs_self y)⟩
  rw [neg_add]
  have hx : -abs x ≤ x := by have := neg_le_neg (neg_le_abs x); rwa [neg_neg] at this
  have hy : -abs y ≤ y := by have := neg_le_neg (neg_le_abs y); rwa [neg_neg] at this
  exact add_le_add hx hy

theorem abs_sub_comm (x y : Q) : abs (x - y) = abs (y - x) := by
  rw [← neg_sub y x, abs_neg]

theorem abs_mul (x y : Q) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg hx (neg_nonneg.mpr hy)
      rw [mul_neg] at this
      exact neg_nonneg.mp this
    rw [abs_of_nonpos hxy, mul_neg]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg (neg_nonneg.mpr hx) hy
      rw [neg_mul] at this
      exact neg_nonneg.mp this
    rw [abs_of_nonpos hxy, neg_mul]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    have hxy : 0 ≤ x * y := by
      have := mul_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
      rwa [neg_mul_neg] at this
    rw [abs_of_nonneg hxy, neg_mul_neg]

theorem abs_sq (x : Q) : (abs x) ^ 2 = x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, sq_neg]

theorem abs_pow (x : Q) (n : Nat) : abs (x ^ n) = (abs x) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, abs_of_nonneg zero_le_one]
  | succ k ih => rw [pow_succ, pow_succ, abs_mul, ih]

theorem abs_even_pow (x : Q) (k : Nat) : (abs x) ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, pow_mul, abs_sq]

theorem abs_eq_zero {x : Q} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := abs_le.mp (le_of_eq_le h)
    rw [neg_zero] at h1
    exact le_antisymm h1.2 h1.1
  · rintro rfl; exact abs_zero
where
  le_of_eq_le {a b : Q} (h : a = b) : a ≤ b := h ▸ le_refl b

theorem sq_le_sq_of_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 ≤ y ^ 2 ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have hyx : y < x := not_le.mp hxy
      have h1 : y ^ 2 < x ^ 2 := by
        rw [pow_two, pow_two]
        have hxpos : 0 < x := lt_of_le_of_lt hy hyx
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hyx) hy)
          (mul_lt_mul_of_pos_right hyx hxpos)
      exact absurd h h1.2
  · intro h
    exact pow_le_pow_left hx h 2

theorem even_pow_le_iff {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : Nat} (hk : 0 < k) :
    x ^ (2 * k) ≤ y ^ (2 * k) ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have hyx : y < x := not_le.mp hxy
      have hxpos : 0 < x := lt_of_le_of_lt hy hyx
      have hpow : y ^ (2 * k) < x ^ (2 * k) := by
        have h2k : 0 < 2 * k := Nat.mul_pos (by decide) hk
        match hm : 2 * k with
        | 0 => exact absurd hm (Nat.ne_of_gt h2k)
        | m + 1 =>
            clear h2k hm h
            induction m with
            | zero =>
                change y ^ (1 : Nat) < x ^ (1 : Nat)
                simpa only [pow_one] using hyx
            | succ j ih =>
                rw [pow_succ, pow_succ]
                exact lt_of_le_of_lt
                  (mul_le_mul_of_nonneg_right (le_of_lt ih) hy)
                  (mul_lt_mul_of_pos_left hyx (pow_pos hxpos (j + 1)))
      exact absurd h hpow.2
  · intro h
    exact pow_le_pow_left hx h (2 * k)

theorem le_abs_iff_even_pow {t x : Q} (ht : 0 ≤ t) {k : Nat} (hk : 0 < k) :
    t ≤ abs x ↔ t ^ (2 * k) ≤ x ^ (2 * k) := by
  rw [← abs_even_pow x k, even_pow_le_iff ht (abs_nonneg x) hk]

/-! ### Finite Sums over Fin n -/

def finSum : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero (n : Nat) : finSum (fun (_ : Fin n) => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSum; rw [ih, zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold finSum
      rw [h 0, ih (fun i => h i.succ)]

theorem finSum_add {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => unfold finSum; rw [add_zero]
  | succ k ih =>
      unfold finSum
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      rw [add_assoc, ← add_assoc (g 0), add_comm (g 0), add_assoc, ← add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → Q) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => unfold finSum; rw [neg_zero]
  | succ k ih =>
      unfold finSum
      rw [ih (fun i => f i.succ), neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  simp only [sub_eq_add_neg, finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => unfold finSum; rw [mul_zero]
  | succ k ih =>
      unfold finSum
      rw [ih (fun i => f i.succ), left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => unfold finSum; rw [zero_mul]
  | succ k ih =>
      unfold finSum
      rw [ih (fun i => f i.succ), right_distrib]

theorem finSum_div_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finSum (fun i => f i / c) = finSum f / c := by
  simp only [div_eq_mul_inv, finSum_mul_right]

theorem finSum_const (n : Nat) (c : Q) :
    finSum (fun (_ : Fin n) => c) = ofNat n * c := by
  induction n with
  | zero => unfold finSum; change (0 : Q) = (0 : Q) * c; rw [zero_mul]
  | succ k ih =>
      unfold finSum
      rw [ih, ofNat_succ, right_distrib, one_mul, add_comm]

theorem finSum_nonneg {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
      unfold finSum
      exact add_nonneg (hf 0) (ih (fun i => hf i.succ))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
      unfold finSum
      exact add_le_add (h 0) (ih (fun i => h i.succ))

theorem finSum_eq_zero_iff_of_nonneg {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
      exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ k ih =>
      constructor
      · intro hsum i
        unfold finSum at hsum
        have htail_nn : 0 ≤ finSum (fun j => f j.succ) := finSum_nonneg (fun j => hf j.succ)
        have h0_le : f 0 ≤ 0 := by
          have := le_add_of_nonneg_right (x := f 0) htail_nn
          rwa [hsum] at this
        have h0_eq : f 0 = 0 := le_antisymm h0_le (hf 0)
        rw [h0_eq, zero_add] at hsum
        have htail_zero := (ih (fun j => hf j.succ)).mp hsum
        refine Fin.cases h0_eq (fun j => htail_zero j) i
      · intro hall
        unfold finSum
        rw [hall 0, zero_add, (ih (fun j => hf j.succ)).mpr (fun j => hall j.succ)]

theorem abs_finSum_le {n : Nat} (f : Fin n → Q) :
    abs (finSum f) ≤ finSum (fun i => abs (f i)) := by
  induction n with
  | zero => unfold finSum; rw [abs_zero]; exact le_refl 0
  | succ k ih =>
      unfold finSum
      exact le_trans (abs_add_le _ _) (add_le_add_left (ih (fun i => f i.succ)) _)

theorem finSum_zero_len (f : Fin 0 → Q) : finSum f = 0 := rfl
theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Q) :
    finSum f = f 0 + finSum (fun i => f i.succ) := rfl

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      rw [finSum_zero_len]
      symm
      exact finSum_zero n
  | succ k ih =>
      rw [finSum_succ]
      rw [ih (fun i j => f i.succ j)]
      rw [← finSum_add]
      rfl

theorem finSum_mul_finSum {m n : Nat} (f : Fin m → Q) (g : Fin n → Q) :
    finSum f * finSum g = finSum (fun i => finSum (fun j => f i * g j)) := by
  induction m with
  | zero => rw [finSum_zero_len, zero_mul, finSum_zero_len]
  | succ k ih =>
      rw [finSum_succ, right_distrib, ih (fun i => f i.succ), ← finSum_mul_left]
      rfl

theorem finSum_snoc {n : Nat} (f : Fin (n + 1) → Q) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero =>
      rw [finSum_succ, finSum_zero_len, finSum_zero_len, add_zero, zero_add]
      rfl
  | succ k ih =>
      rw [finSum_succ f, ih (fun i => f i.succ), ← add_assoc]
      rfl

theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin n → Q) :
    finSum (fun i : Fin m => f (Fin.cast h i)) = finSum f := by
  subst h
  rfl

theorem finSum_add_split {m n : Nat} (f : Fin (m + n) → Q) :
    finSum f =
      finSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero =>
      rw [finSum_zero_len, add_zero]
      apply finSum_congr
      intro i
      congr 1
  | succ k ih =>
      have hf : finSum f = finSum (fun t : Fin (m + k) => f t.castSucc) + f (Fin.last (m + k)) :=
        finSum_snoc f
      rw [hf, ih (fun t => f t.castSucc),
          finSum_snoc (fun j : Fin (k + 1) => f (Fin.natAdd m j)), add_assoc]
      rfl

theorem finSum_prod {m n : Nat} (f : Fin (m * n) → Q) :
    finSum f =
      finSum (fun i : Fin m =>
        finSum (fun j : Fin n =>
          f ⟨i.val * n + j.val, by
            have hi : i.val + 1 ≤ m := i.isLt
            have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
            have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
            have h3 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩)) := by
  induction m with
  | zero =>
      have h0 : 0 = 0 * n := (Nat.zero_mul n).symm
      rw [← finSum_cast h0 f]
      rfl
  | succ k ih =>
      have hmul : k * n + n = (k + 1) * n := (Nat.succ_mul k n).symm
      rw [← finSum_cast hmul f]
      rw [finSum_add_split]
      rw [ih]
      rw [finSum_snoc]
      rfl

/-- Weighted Cauchy-Schwarz inequality over Fin n (pure rational algebra, zero roots). -/
theorem finSum_weighted_cauchy_schwarz {n : Nat} (w a b : Fin n → Q)
    (hw : ∀ i, 0 ≤ w i) :
    (finSum (fun i => w i * a i * b i)) ^ 2 ≤
      finSum (fun i => w i * (a i) ^ 2) * finSum (fun i => w i * (b i) ^ 2) := by
  have hnn : 0 ≤ finSum (fun i => finSum (fun j => w i * w j * (a i * b j - a j * b i) ^ 2)) := by
    apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  have hexpand :
      finSum (fun i => finSum (fun j => w i * w j * (a i * b j - a j * b i) ^ 2)) =
      2 * (finSum (fun i => w i * (a i) ^ 2) * finSum (fun j => w j * (b j) ^ 2)) -
      2 * (finSum (fun i => w i * a i * b i)) ^ 2 := by
    have hpt : ∀ i j : Fin n,
        w i * w j * (a i * b j - a j * b i) ^ 2 =
        (w i * (a i) ^ 2) * (w j * (b j) ^ 2) +
        (w i * (b i) ^ 2) * (w j * (a j) ^ 2) -
        2 * ((w i * a i * b i) * (w j * a j * b j)) := by
      intro i j
      rw [sub_sq, mul_pow, mul_pow, left_distrib, mul_sub]
      have t1 : w i * w j * ((a i) ^ 2 * (b j) ^ 2) = (w i * (a i) ^ 2) * (w j * (b j) ^ 2) := by
        rw [mul_assoc, mul_assoc, ← mul_assoc (w j) ((a i) ^ 2), mul_comm (w j) ((a i) ^ 2),
            mul_assoc ((a i) ^ 2)]
      have t2 : w i * w j * ((a j) ^ 2 * (b i) ^ 2) = (w i * (b i) ^ 2) * (w j * (a j) ^ 2) := by
        rw [mul_comm ((a j) ^ 2) ((b i) ^ 2), mul_assoc, mul_assoc,
            ← mul_assoc (w j) ((b i) ^ 2), mul_comm (w j) ((b i) ^ 2), mul_assoc ((b i) ^ 2)]
      have t3 : w i * w j * (2 * (a i * b j) * (a j * b i)) =
          2 * ((w i * a i * b i) * (w j * a j * b j)) := by
        have hrearr : w i * w j * (a i * b j * (a j * b i)) =
            (w i * a i * b i) * (w j * a j * b j) := by
          simp only [mul_assoc]
          congr 1
          rw [mul_comm (w j) (a i * (b j * (a j * b i)))]
          simp only [mul_assoc]
          congr 1
          rw [mul_comm (b j) (a j * (b i * w j))]
          simp only [mul_assoc]
          rw [mul_comm (a j) (b i * (w j * b j))]
          simp only [mul_assoc]
          congr 1
          rw [mul_comm (b j) (a j)]
        calc
          w i * w j * (2 * (a i * b j) * (a j * b i))
              = 2 * (w i * w j * (a i * b j * (a j * b i))) := by
                  rw [mul_assoc 2, mul_comm (w i * w j) (2 * _), mul_assoc 2,
                      mul_comm (a i * b j * (a j * b i)) (w i * w j)]
          _ = 2 * ((w i * a i * b i) * (w j * a j * b j)) := by rw [hrearr]
      rw [t1, t2, t3]
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(2 * _)), ← add_assoc]
    calc
      finSum (fun i => finSum (fun j => w i * w j * (a i * b j - a j * b i) ^ 2))
          = finSum (fun i => finSum (fun j =>
              ((w i * (a i) ^ 2) * (w j * (b j) ^ 2) +
               (w i * (b i) ^ 2) * (w j * (a j) ^ 2)) -
              2 * ((w i * a i * b i) * (w j * a j * b j)))) := by
                apply finSum_congr; intro i; apply finSum_congr; intro j; exact hpt i j
      _ = finSum (fun i => finSum (fun j => (w i * (a i) ^ 2) * (w j * (b j) ^ 2))) +
          finSum (fun i => finSum (fun j => (w i * (b i) ^ 2) * (w j * (a j) ^ 2))) -
          finSum (fun i => finSum (fun j => 2 * ((w i * a i * b i) * (w j * a j * b j)))) := by
            simp only [finSum_sub, finSum_add]
      _ = finSum (fun i => w i * (a i) ^ 2) * finSum (fun j => w j * (b j) ^ 2) +
          finSum (fun i => w i * (b i) ^ 2) * finSum (fun j => w j * (a j) ^ 2) -
          2 * (finSum (fun i => w i * a i * b i) * finSum (fun j => w j * a j * b j)) := by
            rw [← finSum_mul_finSum (fun i => w i * (a i) ^ 2) (fun j => w j * (b j) ^ 2),
                ← finSum_mul_finSum (fun i => w i * (b i) ^ 2) (fun j => w j * (a j) ^ 2)]
            congr 1
            have h2 : finSum (fun i => finSum (fun j => 2 * (w i * a i * b i * (w j * a j * b j)))) =
                2 * finSum (fun i => finSum (fun j => (w i * a i * b i) * (w j * a j * b j))) := by
              rw [← finSum_mul_left (2 : Q)]
              apply finSum_congr; intro i
              exact finSum_mul_left (2 : Q) _
            rw [h2, ← finSum_mul_finSum]
      _ = 2 * (finSum (fun i => w i * (a i) ^ 2) * finSum (fun j => w j * (b j) ^ 2)) -
          2 * (finSum (fun i => w i * a i * b i)) ^ 2 := by
            let A := finSum (fun i => w i * (a i) ^ 2)
            let B := finSum (fun j => w j * (b j) ^ 2)
            let C := finSum (fun i => w i * a i * b i)
            change A * B + B * A - 2 * (C * C) = 2 * (A * B) - 2 * C ^ 2
            rw [mul_comm B A, ← pow_two C, two_eq_one_add_one, right_distrib (1 : Q) 1 (A * B), one_mul]
  rw [hexpand] at hnn
  have hle := sub_nonneg.mp hnn
  exact le_of_mul_le_mul_left hle two_pos

/-- Standard Cauchy-Schwarz inequality over Fin n. -/
theorem finSum_cauchy_schwarz {n : Nat} (a b : Fin n → Q) :
    (finSum (fun i => a i * b i)) ^ 2 ≤
      finSum (fun i => (a i) ^ 2) * finSum (fun i => (b i) ^ 2) := by
  have h := finSum_weighted_cauchy_schwarz (fun _ => (1 : Q)) a b (fun _ => zero_le_one)
  simpa only [one_mul] using h

/-- Titu's Lemma (Engel form of Cauchy-Schwarz) over Fin n:
    if b_i ≥ 0 and (b_i = 0 → a_i = 0), then (∑ a_i)^2 / (∑ b_i) ≤ ∑ (a_i^2 / b_i). -/
theorem finSum_titu {n : Nat} (a b : Fin n → Q)
    (hb : ∀ i, 0 ≤ b i) (habs : ∀ i, b i = 0 → a i = 0) :
    (finSum a) ^ 2 / finSum b ≤ finSum (fun i => (a i) ^ 2 / b i) := by
  have hsum_nn : 0 ≤ finSum b := finSum_nonneg hb
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · have hb0 : ∀ i, b i = 0 := (finSum_eq_zero_iff_of_nonneg hb).mp hzero.symm
    have ha0 : ∀ i, a i = 0 := fun i => habs i (hb0 i)
    rw [← hzero, div_zero]
    apply finSum_nonneg
    intro i
    exact div_nonneg (sq_nonneg _) (hb i)
  · rw [div_le_iff₀ hpos]
    have hcs := finSum_weighted_cauchy_schwarz b (fun i => a i / b i) (fun _ => (1 : Q)) hb
    have hL : finSum (fun i => b i * (a i / b i) * 1) = finSum a := by
      apply finSum_congr; intro i
      rw [mul_one]
      by_cases hbi : b i = 0
      · rw [hbi, zero_mul, habs i hbi]
      · rw [mul_comm, div_mul_cancel₀ _ hbi]
    have hR1 : finSum (fun i => b i * (a i / b i) ^ 2) = finSum (fun i => (a i) ^ 2 / b i) := by
      apply finSum_congr; intro i
      by_cases hbi : b i = 0
      · rw [hbi, zero_mul, div_zero]
      · rw [div_pow, pow_two (b i), mul_div_assoc, ← div_div, mul_div_cancel_left₀ _ hbi]
    have hR2 : finSum (fun i => b i * (1 : Q) ^ 2) = finSum b := by
      apply finSum_congr; intro i
      rw [one_pow, mul_one]
    rw [hL, hR1, hR2] at hcs
    exact hcs

end Q

/-- Choice-free natural division bound: if a < b * c, then a / b < c. -/
theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / b < c := by
  rcases Nat.lt_or_ge (a / b) c with hlt | hge
  · exact hlt
  · have h1 : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have h2 : b * (a / b) ≤ b * (a / b) + a % b := Nat.le_add_right _ _
    have h3 : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have h4 : b * c ≤ a := Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq h3))
    exact absurd (Nat.lt_of_lt_of_le h h4) (Nat.lt_irrefl a)

end DiscreteProb
