-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# Choice-Free Exact Ordered Rational Field `Q` (`Init`-Only)

Constructive exact rationals as a quotient of `(num : Int, den : Nat, den_pos : 0 < den)`
with decidable equality and order, finite sums, Archimedean ceiling, and the exact
weighted variance decomposition underlying Szemerédi's energy-increment method.
Zero external dependencies, zero `Classical.choice`, zero `sorry`.
-/

namespace Regularity

instance instAssocIntAdd : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
instance instCommIntAdd : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩
instance instAssocIntMul : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
instance instCommIntMul : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

/-- Raw fraction with strictly positive natural denominator. -/
structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RawQ

def equiv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RawQ) : equiv a a := rfl

theorem equiv_symm {a b : RawQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawQ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at h1 h2 ⊢
  have hbd : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hchain : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    have s1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    have s2 : b.num * (a.den : Int) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    have s3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    rw [s1, h1, s2, h2, s3]
  exact Int.eq_of_mul_eq_mul_right hbd hchain

instance setoid : Setoid RawQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def add (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RawQ) : RawQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RawQ) : RawQ :=
  if h : a.num = 0 then
    ⟨0, 1, Nat.zero_lt_one⟩
  else if 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def beq (a b : RawQ) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def ble (a b : RawQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def le (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def natFloorAbs (a : RawQ) : Nat :=
  a.num.natAbs / a.den

theorem add_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have t1' : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  have t2' : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  rw [t1, t1', t2, t2', ha, hb]

theorem neg_resp {a b : RawQ} (h : equiv a b) : equiv (neg a) (neg b) := by
  unfold equiv neg at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mul a1 b1) (mul a2 b2) := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  have s1 : a1.num * b1.num * ((a2.den : Int) * (b2.den : Int)) =
      (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
  have s2 : a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) =
      (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by ac_rfl
  rw [s1, s2, ha, hb]

theorem inv_resp {a b : RawQ} (h : equiv a b) : equiv (inv a) (inv b) := by
  unfold equiv inv at *
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha0, Int.zero_mul] at h
      exact (Int.mul_eq_zero.mp h.symm).resolve_right (by omega)
    simp [ha0, hb0]
  · have hb0 : b.num ≠ 0 := by
      intro hb0
      rw [hb0, Int.zero_mul] at h
      exact ha0 ((Int.mul_eq_zero.mp h).resolve_right (by omega))
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := by
        have hpos : 0 < a.num * (b.den : Int) := Int.mul_pos hap hbd
        rw [h] at hpos
        by_cases hle : b.num ≤ 0
        · have : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
          omega
        · omega
      simp [ha0, hb0, hap, hbp]
      have ha_abs : (a.num.natAbs : Int) = a.num := by omega
      have hb_abs : (b.num.natAbs : Int) = b.num := by omega
      rw [ha_abs, hb_abs]
      have s1 : (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
      have s2 : (b.den : Int) * a.num = a.num * (b.den : Int) := Int.mul_comm _ _
      rw [s1, s2, h]
    · have hbp : ¬ 0 < b.num := by
        intro hbp
        have hpos : 0 < b.num * (a.den : Int) := Int.mul_pos hbp had
        rw [← h] at hpos
        have : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      simp [ha0, hb0, hap, hbp]
      have ha_abs : (a.num.natAbs : Int) = -a.num := by omega
      have hb_abs : (b.num.natAbs : Int) = -b.num := by omega
      rw [ha_abs, hb_abs, Int.neg_mul_neg, Int.neg_mul_neg]
      have s1 : (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
      have s2 : (b.den : Int) * a.num = a.num * (b.den : Int) := Int.mul_comm _ _
      rw [s1, s2, h]

theorem beq_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    beq a1 b1 = beq a2 b2 := by
  unfold beq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => equiv_trans (equiv_symm ha) (equiv_trans h hb),
         fun h => equiv_trans ha (equiv_trans h (equiv_symm hb))⟩

theorem le_resp_aux {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2)
    (h : le a1 b1) : le a2 b2 := by
  unfold equiv le at *
  have ha1d : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hb1d : (0 : Int) < (b1.den : Int) := by have := b1.den_pos; omega
  have ha2d : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  have hb2d : (0 : Int) < (b2.den : Int) := by have := b2.den_pos; omega
  have hmul : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha2d hb2d))
  have lhs_eq : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have rhs_eq : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  rw [lhs_eq, rhs_eq, ha, hb] at hmul
  have lhs2 : a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) =
      (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have rhs2 : b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) =
      (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  rw [lhs2, rhs2] at hmul
  exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos ha1d hb1d)

theorem ble_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    ble a1 b1 = ble a2 b2 := by
  unfold ble
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨le_resp_aux ha hb, le_resp_aux (equiv_symm ha) (equiv_symm hb)⟩

theorem natFloorAbs_resp {a b : RawQ} (h : equiv a b) : natFloorAbs a = natFloorAbs b := by
  unfold equiv natFloorAbs at *
  have habs : a.num.natAbs * b.den = b.num.natAbs * a.den := by
    have h1 := congrArg Int.natAbs h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have h1 : (a.num.natAbs * b.den) / (a.den * b.den) = a.num.natAbs / a.den :=
    Nat.mul_div_mul_right _ _ b.den_pos
  have h2 : (b.num.natAbs * a.den) / (b.den * a.den) = b.num.natAbs / b.den :=
    Nat.mul_div_mul_right _ _ a.den_pos
  rw [← h1, ← h2, habs, Nat.mul_comm a.den b.den]

end RawQ

/-- Choice-free exact rational numbers. -/
def Q : Type := Quotient RawQ.setoid

namespace Q

def ofRaw (x : RawQ) : Q := Quotient.mk RawQ.setoid x

def mk (num : Int) (den : Nat) (h : 0 < den) : Q :=
  ofRaw ⟨num, den, h⟩

def ofInt (z : Int) : Q := mk z 1 Nat.zero_lt_one

def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : Zero Q := ⟨ofNat 0⟩
instance : One Q := ⟨ofNat 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def add (a b : Q) : Q :=
  Quotient.liftOn₂ a b (fun x y => Quotient.mk RawQ.setoid (RawQ.add x y))
    (fun _ _ _ _ ha hb => Quotient.sound (RawQ.add_resp ha hb))

def neg (a : Q) : Q :=
  Quotient.liftOn a (fun x => Quotient.mk RawQ.setoid (RawQ.neg x))
    (fun _ _ h => Quotient.sound (RawQ.neg_resp h))

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  Quotient.liftOn₂ a b (fun x y => Quotient.mk RawQ.setoid (RawQ.mul x y))
    (fun _ _ _ _ ha hb => Quotient.sound (RawQ.mul_resp ha hb))

def inv (a : Q) : Q :=
  Quotient.liftOn a (fun x => Quotient.mk RawQ.setoid (RawQ.inv x))
    (fun _ _ h => Quotient.sound (RawQ.inv_resp h))

def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def beq (a b : Q) : Bool :=
  Quotient.liftOn₂ a b RawQ.beq (fun _ _ _ _ ha hb => RawQ.beq_resp ha hb)

def ble (a b : Q) : Bool :=
  Quotient.liftOn₂ a b RawQ.ble (fun _ _ _ _ ha hb => RawQ.ble_resp ha hb)

def le (a b : Q) : Prop := ble a b = true
def lt (a b : Q) : Prop := le a b ∧ ¬ le b a

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem beq_eq_true_iff (a b : Q) : beq a b = true ↔ a = b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      change RawQ.beq x y = true ↔ Quotient.mk RawQ.setoid x = Quotient.mk RawQ.setoid y
      unfold RawQ.beq
      simp only [decide_eq_true_eq]
      exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

instance instDecidableEq : DecidableEq Q := fun a b =>
  match h : beq a b with
  | true => isTrue ((beq_eq_true_iff a b).mp h)
  | false => isFalse (fun heq => by rw [(beq_eq_true_iff a b).mpr heq] at h; exact Bool.noConfusion h)

instance instDecidableLE (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (ble a b = true))

instance instDecidableLT (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

def sq (a : Q) : Q := a * a

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => a * pow a n

instance : HPow Q Nat Q := ⟨pow⟩

def abs (a : Q) : Q := if 0 ≤ a then a else -a

def min (a b : Q) : Q := if a ≤ b then a else b

def natFloorAbs (a : Q) : Nat :=
  Quotient.liftOn a RawQ.natFloorAbs (fun _ _ h => RawQ.natFloorAbs_resp h)

def ceilNat (a : Q) : Nat := natFloorAbs a + 1

/-! ### Algebraic Field Axioms -/

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.add x y) (RawQ.add y x)
    unfold RawQ.equiv RawQ.add
    simp only [Int.natCast_mul]
    rw [Int.add_comm (x.num * (y.den : Int)), Int.mul_comm (x.den : Int) (y.den : Int)]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.add (RawQ.add x y) z) (RawQ.add x (RawQ.add y z))
    unfold RawQ.equiv RawQ.add
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : x.num * (y.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        x.num * ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by ac_rfl
    have h2 : y.num * (x.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        y.num * (z.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by ac_rfl
    have h3 : z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        z.num * (y.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc]

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.add ⟨0, 1, Nat.zero_lt_one⟩ x) x
    unfold RawQ.equiv RawQ.add
    simp

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_left_neg (a : Q) : -a + a = 0 := by
  induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.add (RawQ.neg x) x) ⟨0, 1, Nat.zero_lt_one⟩
    unfold RawQ.equiv RawQ.add RawQ.neg
    simp only [Int.neg_mul, Int.add_left_neg, Int.zero_mul]

theorem add_right_neg (a : Q) : a + -a = 0 := by rw [add_comm, add_left_neg]

theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl

theorem sub_self (a : Q) : a - a = 0 := add_right_neg a

theorem add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : Q) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.neg (RawQ.neg x)) x
    unfold RawQ.equiv RawQ.neg
    simp

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound
  show RawQ.equiv (RawQ.neg ⟨0, 1, Nat.zero_lt_one⟩) ⟨0, 1, Nat.zero_lt_one⟩
  unfold RawQ.equiv RawQ.neg
  simp

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.neg (RawQ.add x y)) (RawQ.add (RawQ.neg x) (RawQ.neg y))
    unfold RawQ.equiv RawQ.neg RawQ.add
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem neg_sub (a b : Q) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem sub_zero (a : Q) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : Q) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul x y) (RawQ.mul y x)
    unfold RawQ.equiv RawQ.mul
    simp only [Int.natCast_mul]
    ac_rfl

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul (RawQ.mul x y) z) (RawQ.mul x (RawQ.mul y z))
    unfold RawQ.equiv RawQ.mul
    simp only [Int.natCast_mul]
    ac_rfl

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul ⟨1, 1, Nat.zero_lt_one⟩ x) x
    unfold RawQ.equiv RawQ.mul
    simp

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul ⟨0, 1, Nat.zero_lt_one⟩ x) ⟨0, 1, Nat.zero_lt_one⟩
    unfold RawQ.equiv RawQ.mul
    simp

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul x (RawQ.add y z)) (RawQ.add (RawQ.mul x y) (RawQ.mul x z))
    unfold RawQ.equiv RawQ.mul RawQ.add
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have h1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
        x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have h2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
        x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    rw [h1, h2]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Q) : -a * b = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul (RawQ.neg x) y) (RawQ.neg (RawQ.mul x y))
    unfold RawQ.equiv RawQ.mul RawQ.neg
    rw [Int.neg_mul]

theorem mul_neg (a b : Q) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ x =>
    have hx0 : x.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      show RawQ.equiv x ⟨0, 1, Nat.zero_lt_one⟩
      unfold RawQ.equiv
      simp [h0]
    apply Quotient.sound
    show RawQ.equiv (RawQ.mul x (RawQ.inv x)) ⟨1, 1, Nat.zero_lt_one⟩
    unfold RawQ.equiv RawQ.mul RawQ.inv
    by_cases hpos : 0 < x.num
    · simp [hx0, hpos]
      have habs : (x.num.natAbs : Int) = x.num := by omega
      rw [habs, Int.mul_comm]
    · simp [hx0, hpos]
      have habs : (x.num.natAbs : Int) = -x.num := by omega
      rw [habs, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem div_eq_mul_inv (a b : Q) : a / b = a * inv b := rfl

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem mul_div_cancel (a : Q) {b : Q} (hb : b ≠ 0) : a * b / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_mul_cancel (a : Q) {b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem inv_one : inv (1 : Q) = 1 := by
  have h : (1 : Q) * inv 1 = 1 := mul_inv_cancel (by decide)
  rw [one_mul] at h
  exact h

theorem div_one (a : Q) : a / 1 = a := by
  rw [div_eq_mul_inv, inv_one, mul_one]

theorem zero_div (a : Q) : 0 / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem div_add_div_same (a b c : Q) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem mul_div_assoc (a b c : Q) : a * b / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_mul_eq_mul_div (a b c : Q) : a / c * b = a * b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv c) b, ← mul_assoc]

theorem inv_mul_rev (a b : Q) (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv b * inv a := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (fun z => inv a * z) h
    simp only [mul_zero] at h1
    rw [← mul_assoc, inv_mul_cancel ha, one_mul] at h1
    exact hb h1
  have h1 : (a * b) * (inv b * inv a) = 1 := by
    rw [mul_assoc, ← mul_assoc b (inv b) (inv a), mul_inv_cancel hb, one_mul, mul_inv_cancel ha]
  have h2 := congrArg (fun z => inv (a * b) * z) h1
  rw [← mul_assoc, inv_mul_cancel hab, one_mul, mul_one] at h2
  exact h2.symm

theorem div_div (a b c : Q) (hb : b ≠ 0) (hc : c ≠ 0) : a / b / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, inv_mul_rev b c hb hc, mul_comm (inv c)]

theorem sq_eq_mul (a : Q) : sq a = a * a := rfl

instance instAssocQAdd : Std.Associative (α := Q) (· + ·) := ⟨add_assoc⟩
instance instCommQAdd : Std.Commutative (α := Q) (· + ·) := ⟨add_comm⟩
instance instAssocQMul : Std.Associative (α := Q) (· * ·) := ⟨mul_assoc⟩
instance instCommQMul : Std.Commutative (α := Q) (· * ·) := ⟨mul_comm⟩

theorem sq_sub (a b : Q) : sq (a - b) = sq a - ofNat 2 * a * b + sq b := by
  unfold sq
  rw [sub_mul, mul_sub, mul_sub]
  have h2 : ofNat 2 = (1 : Q) + 1 := by
    apply Quotient.sound
    show RawQ.equiv ⟨2, 1, Nat.zero_lt_one⟩ (RawQ.add ⟨1, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩)
    unfold RawQ.equiv RawQ.add; simp
  rw [h2, right_distrib, one_mul, right_distrib]
  have hab : b * a = a * b := mul_comm b a
  rw [hab]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [neg_add, neg_add, neg_neg]
  ac_rfl

/-! ### `ofNat` Embedding -/

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show RawQ.equiv ⟨((m + n : Nat) : Int), 1, Nat.zero_lt_one⟩
    (RawQ.add ⟨(m : Int), 1, Nat.zero_lt_one⟩ ⟨(n : Int), 1, Nat.zero_lt_one⟩)
  unfold RawQ.equiv RawQ.add
  simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  show RawQ.equiv ⟨((m * n : Nat) : Int), 1, Nat.zero_lt_one⟩
    (RawQ.mul ⟨(m : Int), 1, Nat.zero_lt_one⟩ ⟨(n : Int), 1, Nat.zero_lt_one⟩)
  unfold RawQ.equiv RawQ.mul
  simp [Int.natCast_mul]

/-! ### Order Axioms -/

theorem le_iff_raw (x y : RawQ) :
    ofRaw x ≤ ofRaw y ↔
    x.num * (y.den : Int) ≤ y.num * (x.den : Int) := by
  show RawQ.ble x y = true ↔ _
  unfold RawQ.ble
  simp only [decide_eq_true_eq]

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ x =>
    change ofRaw x ≤ ofRaw x
    rw [le_iff_raw]
    exact Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
    change ofRaw x ≤ ofRaw y at h1
    change ofRaw y ≤ ofRaw z at h2
    change ofRaw x ≤ ofRaw z
    rw [le_iff_raw] at h1 h2 ⊢
    have hyd : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    have hzd : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
    have hxd : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
    have s1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hzd)
    have s2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hxd)
    have eq1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have eq2 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by ac_rfl
    have eq3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
    rw [eq1] at s1
    have s3 := Int.le_trans s1 s2
    rw [eq2, eq3] at s3
    exact Int.le_of_mul_le_mul_right s3 hyd

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    change ofRaw x ≤ ofRaw y at h1
    change ofRaw y ≤ ofRaw x at h2
    rw [le_iff_raw] at h1 h2
    apply Quotient.sound
    exact Int.le_antisymm h1 h2

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    change ofRaw x ≤ ofRaw y ∨ ofRaw y ≤ ofRaw x
    rw [le_iff_raw, le_iff_raw]
    exact Int.le_total _ _

theorem lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := Iff.rfl

theorem lt_iff_raw (x y : RawQ) :
    ofRaw x < ofRaw y ↔
    x.num * (y.den : Int) < y.num * (x.den : Int) := by
  rw [lt_iff_le_not_le, le_iff_raw, le_iff_raw]
  constructor
  · rintro ⟨hle, hnot⟩
    exact Int.lt_of_not_ge hnot
  · intro hlt
    exact ⟨Int.le_of_lt hlt, Int.not_le_of_gt hlt⟩

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem ne_of_lt {a b : Q} (h : a < b) : a ≠ b := by
  intro heq; rw [heq] at h; exact h.2 (le_refl b)

theorem ne_of_gt {a b : Q} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_irrefl (a : Q) : ¬ a < a := fun h => h.2 (le_refl a)

theorem not_lt_of_le {a b : Q} (h : a ≤ b) : ¬ b < a := fun hlt => hlt.2 h

theorem not_le_of_lt {a b : Q} (h : a < b) : ¬ b ≤ a := h.2

theorem lt_of_not_le {a b : Q} (h : ¬ b ≤ a) : a < b :=
  ⟨(le_total a b).resolve_right h, h⟩

theorem le_of_not_lt {a b : Q} (h : ¬ b < a) : a ≤ b := by
  cases le_total a b with
  | inl hle => exact hle
  | inr hba =>
    by_cases hab : a ≤ b
    · exact hab
    · exact absurd ⟨hba, hab⟩ h

theorem lt_or_ge (a b : Q) : a < b ∨ b ≤ a := by
  by_cases h : b ≤ a
  · exact Or.inr h
  · exact Or.inl (lt_of_not_le h)

theorem le_or_gt (a b : Q) : a ≤ b ∨ b < a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · exact Or.inr (lt_of_not_le h)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

theorem ofNat_le (m n : Nat) : ofNat m ≤ ofNat n ↔ m ≤ n := by
  show ofRaw ⟨(m : Int), 1, Nat.zero_lt_one⟩ ≤ ofRaw ⟨(n : Int), 1, Nat.zero_lt_one⟩ ↔ m ≤ n
  rw [le_iff_raw]
  simp

theorem ofNat_lt (m n : Nat) : ofNat m < ofNat n ↔ m < n := by
  show ofRaw ⟨(m : Int), 1, Nat.zero_lt_one⟩ < ofRaw ⟨(n : Int), 1, Nat.zero_lt_one⟩ ↔ m < n
  rw [lt_iff_raw]
  simp

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := (ofNat_le 0 n).mpr (Nat.zero_le n)

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Q) < ofNat n := (ofNat_lt 0 n).mpr h

theorem ofNat_ne_zero {n : Nat} (h : 0 < n) : ofNat n ≠ 0 := ne_of_gt (ofNat_pos h)

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
    change ofRaw x ≤ ofRaw y at h
    rw [le_iff_raw] at h
    show ofRaw (RawQ.add x z) ≤ ofRaw (RawQ.add y z)
    rw [le_iff_raw]
    unfold RawQ.add
    simp only [Int.natCast_mul, Int.add_mul]
    have hzd : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
    have hmul : x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) ≤
        y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hzd hzd))
    have e1 : x.num * (z.den : Int) * ((y.den : Int) * (z.den : Int)) =
        x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    have e2 : y.num * (z.den : Int) * ((x.den : Int) * (z.den : Int)) =
        y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    have e3 : z.num * (x.den : Int) * ((y.den : Int) * (z.den : Int)) =
        z.num * (y.den : Int) * ((x.den : Int) * (z.den : Int)) := by ac_rfl
    rw [e1, e2, e3]
    exact Int.add_le_add_right hmul _

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]
  exact add_le_add_right h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have := add_le_add_right hle (-c)
  rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at this
  exact this

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]
  exact add_lt_add_right h c

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← add_assoc, add_right_neg, zero_add]
  have e2 : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_right_neg, zero_add]
  rw [e1, e2] at h1
  exact h1

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have := add_le_add_right h b
    rw [zero_add, sub_add_cancel] at this
    exact this
  · intro h
    have := add_le_add_right h (-b)
    rw [add_right_neg, ← sub_eq_add_neg] at this
    exact this

theorem sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have := add_lt_add_right h b
    rw [zero_add, sub_add_cancel] at this
    exact this
  · intro h
    have := add_lt_add_right h (-b)
    rw [add_right_neg, ← sub_eq_add_neg] at this
    exact this

theorem le_sub_iff_add_le {a b c : Q} : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h
    have := add_le_add_right h c
    rw [sub_add_cancel] at this
    exact this
  · intro h
    have := add_le_add_right h (-c)
    rw [add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at this
    exact this

theorem sub_le_iff_le_add {a b c : Q} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    have := add_le_add_right h b
    rw [sub_add_cancel] at this
    exact this
  · intro h
    have := add_le_add_right h (-b)
    rw [add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at this
    exact this

theorem sub_le_sub_right {a b : Q} (h : a ≤ b) (c : Q) : a - c ≤ b - c :=
  add_le_add_right h (-c)

theorem sub_le_sub_left {a b : Q} (h : a ≤ b) (c : Q) : c - b ≤ c - a :=
  add_le_add_left (neg_le_neg h) c

theorem lt_sub_iff_add_lt {a b c : Q} : a < b - c ↔ a + c < b := by
  constructor
  · intro h
    have := add_lt_add_right h c
    rw [sub_add_cancel] at this
    exact this
  · intro h
    have := add_lt_add_right h (-c)
    rw [add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at this
    exact this

theorem sub_lt_iff_lt_add {a b c : Q} : a - b < c ↔ a < c + b := by
  constructor
  · intro h
    have := add_lt_add_right h b
    rw [sub_add_cancel] at this
    exact this
  · intro h
    have := add_lt_add_right h (-b)
    rw [add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at this
    exact this

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    change ofRaw ⟨0, 1, Nat.zero_lt_one⟩ ≤ ofRaw x at ha
    change ofRaw ⟨0, 1, Nat.zero_lt_one⟩ ≤ ofRaw y at hb
    show ofRaw ⟨0, 1, Nat.zero_lt_one⟩ ≤ ofRaw (RawQ.mul x y)
    rw [le_iff_raw] at ha hb ⊢
    unfold RawQ.mul
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
    change ofRaw ⟨0, 1, Nat.zero_lt_one⟩ < ofRaw x at ha
    change ofRaw ⟨0, 1, Nat.zero_lt_one⟩ < ofRaw y at hb
    show ofRaw ⟨0, 1, Nat.zero_lt_one⟩ < ofRaw (RawQ.mul x y)
    rw [lt_iff_raw] at ha hb ⊢
    unfold RawQ.mul
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
    exact Int.mul_pos ha hb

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

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  cases lt_or_ge 0 (inv a) with
  | inl h => exact h
  | inr hle =>
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [mul_inv_cancel (ne_of_gt ha), mul_zero] at h1
    have h01 : (0 : Q) < 1 := ofNat_pos Nat.zero_lt_one
    exact absurd h1 (not_le_of_lt h01)

theorem inv_nonneg {a : Q} (ha : 0 ≤ a) : 0 ≤ inv a := by
  by_cases h0 : a = 0
  · subst h0
    have : inv (0 : Q) = 0 := by
      apply Quotient.sound
      show RawQ.equiv (RawQ.inv ⟨0, 1, Nat.zero_lt_one⟩) ⟨0, 1, Nat.zero_lt_one⟩
      unfold RawQ.equiv RawQ.inv; simp
    rw [this]
    exact le_refl 0
  · have hpos : 0 < a := ⟨ha, fun h => h0 (le_antisymm h ha)⟩
    exact le_of_lt (inv_pos hpos)

theorem div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  mul_nonneg ha (inv_nonneg hb)

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_le_div_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem div_le_iff {a b c : Q} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rw [div_mul_cancel a (ne_of_gt hb)] at this
    exact this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [← div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at this
    exact this

theorem le_div_iff {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b (ne_of_gt hc)] at this
    exact this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at this
    exact this

theorem div_lt_iff {a b c : Q} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a (ne_of_gt hb)] at this
    exact this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at this
    exact this

theorem lt_div_iff {a b c : Q} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b (ne_of_gt hc)] at this
    exact this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at this
    exact this

theorem div_le_one_of_le {a b : Q} (hab : a ≤ b) (hb : 0 < b) : a / b ≤ 1 := by
  rw [div_le_iff hb, one_mul]
  exact hab

theorem sq_nonneg (a : Q) : 0 ≤ sq a := by
  unfold sq
  cases le_total 0 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := by
      have := neg_le_neg h; rw [neg_zero] at this; exact this
    have hmul := mul_nonneg hneg hneg
    rw [neg_mul, mul_neg, neg_neg] at hmul
    exact hmul

theorem sq_pos_of_pos {a : Q} (ha : 0 < a) : 0 < sq a := mul_pos ha ha

theorem sq_le_sq_of_nonneg {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) : sq a ≤ sq b :=
  mul_le_mul hab hab ha (le_trans ha hab)

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  unfold abs
  split
  · assumption
  · rename_i h
    have hle : a ≤ 0 := le_of_lt (lt_of_not_le h)
    have := neg_le_neg hle
    rw [neg_zero] at this
    exact this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    have hle : a ≤ 0 := le_of_lt (lt_of_not_le h)
    have hneg : 0 ≤ -a := by have := neg_le_neg hle; rw [neg_zero] at this; exact this
    exact le_trans hle hneg

theorem neg_le_abs (a : Q) : -a ≤ abs a := by
  unfold abs
  split
  · rename_i h
    have hneg : -a ≤ 0 := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    exact le_trans hneg h
  · exact le_refl (-a)

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  unfold abs
  by_cases h : 0 ≤ a
  · by_cases h0 : 0 ≤ -a
    · have ha0 : a = 0 := le_antisymm (by have := neg_le_neg h0; rw [neg_neg, neg_zero] at this; exact this) h
      simp [ha0, neg_zero]
    · simp [h, h0, neg_neg]
  · have hneg : 0 ≤ -a := by
      have := neg_le_neg (le_of_lt (lt_of_not_le h)); rw [neg_zero] at this; exact this
    simp [h, hneg]

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  rw [← neg_sub a b, abs_neg]

theorem abs_le {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs a) h)
    rw [neg_neg] at this
    exact this
  · rintro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem lt_abs {a b : Q} : b < abs a ↔ b < a ∨ b < -a := by
  unfold abs
  split
  · rename_i h
    constructor
    · intro hlt; exact Or.inl hlt
    · rintro (hlt | hlt)
      · exact hlt
      · have hneg : -a ≤ a := le_trans (by have := neg_le_neg h; rw [neg_zero] at this; exact this) h
        exact lt_of_lt_of_le hlt hneg
  · rename_i h
    have hle : a ≤ 0 := le_of_lt (lt_of_not_le h)
    have hpos : a ≤ -a := le_trans hle (by have := neg_le_neg hle; rw [neg_zero] at this; exact this)
    constructor
    · intro hlt; exact Or.inr hlt
    · rintro (hlt | hlt)
      · exact lt_of_lt_of_le hlt hpos
      · exact hlt

theorem abs_sq (a : Q) : sq (abs a) = sq a := by
  unfold abs sq
  split
  · rfl
  · rw [neg_mul, mul_neg, neg_neg]

theorem min_le_left (a b : Q) : min a b ≤ a := by
  unfold min; split
  · exact le_refl a
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem min_le_right (a b : Q) : min a b ≤ b := by
  unfold min; split
  · assumption
  · exact le_refl b

theorem min_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < min a b := by
  unfold min; split
  · exact ha
  · exact hb

theorem pow_pos {a : Q} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => ofNat_pos Nat.zero_lt_one
  | k + 1 => mul_pos ha (pow_pos ha k)

theorem pow_nonneg {a : Q} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => ofNat_nonneg 1
  | k + 1 => mul_nonneg ha (pow_nonneg ha k)

theorem ceilNat_pos (a : Q) : 0 < ceilNat a := Nat.succ_pos _

theorem lt_ceilNat (a : Q) : a < ofNat (ceilNat a) := by
  induction a using Quotient.ind with | _ x =>
    show ofRaw x < ofRaw ⟨((x.num.natAbs / x.den + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
    rw [lt_iff_raw]
    simp only [Int.natCast_one, Int.mul_one]
    have hden : 0 < x.den := x.den_pos
    have hdiv : x.num.natAbs < (x.num.natAbs / x.den + 1) * x.den := by
      have hmod := Nat.div_add_mod x.num.natAbs x.den
      have hlt := Nat.mod_lt x.num.natAbs hden
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x.num.natAbs / x.den) x.den]
      omega
    have hle : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
    have hdivI : (x.num.natAbs : Int) < (((x.num.natAbs / x.den + 1 : Nat) : Int) * (x.den : Int)) := by
      have := Int.ofNat_lt.mpr hdiv
      simpa [Int.natCast_mul] using this
    exact Int.lt_of_le_of_lt hle hdivI

/-! ### Finite Sums over `Nat` and `Q` -/

def sumNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumNat xs f

def sumQ {α : Type} : List α → (α → Q) → Q
  | [], _ => 0
  | x :: xs, f => f x + sumQ xs f

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl
theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := rfl

theorem sumNat_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumNat (l1 ++ l2) f = sumNat l1 f + sumNat l2 f := by
  induction l1 with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumNat]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumNat_eq_of_eq {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumNat_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumNat l (fun x => c * f x) = c * sumNat l f := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumNat l (fun x => f x * c) = sumNat l f * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_mul]

theorem sumNat_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumNat la (fun a => sumNat lb (fun b => f a b)) =
    sumNat lb (fun b => sumNat la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumNat]
    induction lb with
    | nil => rfl
    | cons b bs ihb =>
      simp only [sumNat, Nat.zero_add]
      exact ihb
  | cons a as iha =>
    simp only [sumNat]
    rw [iha, ← sumNat_add]

theorem sumNat_ite_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumNat l (fun x => if p x then f x else 0) +
    sumNat l (fun x => if p x then 0 else f x) = sumNat l f := by
  rw [← sumNat_add]
  apply sumNat_eq_of_eq
  intro x _
  cases p x <;> simp

theorem ofNat_sumNat {α : Type} (l : List α) (f : α → Nat) :
    ofNat (sumNat l f) = sumQ l (fun x => ofNat (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, sumQ]
    rw [ofNat_add, ih]

theorem sumQ_nil {α : Type} (f : α → Q) : sumQ [] f = 0 := rfl
theorem sumQ_cons {α : Type} (x : α) (xs : List α) (f : α → Q) :
    sumQ (x :: xs) f = f x + sumQ xs f := rfl

theorem sumQ_append {α : Type} (l1 l2 : List α) (f : α → Q) :
    sumQ (l1 ++ l2) f = sumQ l1 f + sumQ l2 f := by
  induction l1 with
  | nil => simp [sumQ, zero_add]
  | cons x xs ih => simp [sumQ, ih, add_assoc]

theorem sumQ_eq_of_eq {α : Type} (l : List α) (f g : α → Q)
    (h : ∀ x ∈ l, f x = g x) : sumQ l f = sumQ l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumQ]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumQ_zero {α : Type} (l : List α) : sumQ l (fun _ => (0 : Q)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [sumQ, ih, zero_add]

theorem sumQ_add {α : Type} (l : List α) (f g : α → Q) :
    sumQ l (fun x => f x + g x) = sumQ l f + sumQ l g := by
  induction l with
  | nil => simp [sumQ, zero_add]
  | cons x xs ih =>
    simp only [sumQ, ih]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x) (sumQ xs f), add_assoc, ← add_assoc]

theorem sumQ_sub {α : Type} (l : List α) (f g : α → Q) :
    sumQ l (fun x => f x - g x) = sumQ l f - sumQ l g := by
  induction l with
  | nil => simp [sumQ, sub_self]
  | cons x xs ih =>
    simp only [sumQ, ih]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (-g x), add_comm (-g x) (sumQ xs f), add_assoc, ← add_assoc]

theorem sumQ_mul_left {α : Type} (l : List α) (c : Q) (f : α → Q) :
    sumQ l (fun x => c * f x) = c * sumQ l f := by
  induction l with
  | nil => simp [sumQ, mul_zero]
  | cons x xs ih => simp only [sumQ, ih, left_distrib]

theorem sumQ_mul_right {α : Type} (l : List α) (f : α → Q) (c : Q) :
    sumQ l (fun x => f x * c) = sumQ l f * c := by
  induction l with
  | nil => simp [sumQ, zero_mul]
  | cons x xs ih => simp only [sumQ, ih, right_distrib]

theorem sumQ_const {α : Type} (l : List α) (c : Q) :
    sumQ l (fun _ => c) = ofNat l.length * c := by
  induction l with
  | nil => simp [sumQ, ofNat_zero, zero_mul]
  | cons x xs ih =>
    simp only [sumQ, List.length_cons, ih]
    rw [ofNat_add, ofNat_one, right_distrib, one_mul, add_comm]

theorem sumQ_le_sumQ {α : Type} (l : List α) (f g : α → Q)
    (h : ∀ x ∈ l, f x ≤ g x) : sumQ l f ≤ sumQ l g := by
  induction l with
  | nil => exact le_refl 0
  | cons x xs ih =>
    simp only [sumQ]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumQ_nonneg {α : Type} (l : List α) (f : α → Q)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumQ l f := by
  have h1 := sumQ_le_sumQ l (fun _ => 0) f h
  rw [sumQ_zero] at h1
  exact h1

theorem sumQ_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Q) :
    sumQ la (fun a => sumQ lb (fun b => f a b)) =
    sumQ lb (fun b => sumQ la (fun a => f a b)) := by
  induction la with
  | nil => simp [sumQ, sumQ_zero]
  | cons a as iha =>
    simp only [sumQ]
    rw [iha, ← sumQ_add]

theorem sumQ_ite_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → Q) :
    sumQ l (fun x => if p x then f x else 0) +
    sumQ l (fun x => if p x then 0 else f x) = sumQ l f := by
  rw [← sumQ_add]
  apply sumQ_eq_of_eq
  intro x _
  cases p x <;> simp [zero_add, add_zero]

theorem mem_le_sumQ_of_nonneg {α : Type} (l : List α) (f : α → Q)
    (hnn : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ sumQ l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumQ]
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      have htail : 0 ≤ sumQ xs f := sumQ_nonneg xs f (fun y hy => hnn y (List.mem_cons_of_mem a hy))
      have := add_le_add_left htail (f a)
      rw [add_zero] at this
      exact this
    | inr hmem =>
      have hfx : 0 ≤ f x := hnn x (List.mem_cons_self ..)
      have hrec : f a ≤ sumQ xs f := ih (fun y hy => hnn y (List.mem_cons_of_mem x hy)) hmem
      have := add_le_add hfx hrec
      rw [zero_add] at this
      exact this

theorem sumQ_lt_sumQ_of_exists_lt {α : Type} (l : List α) (f g : α → Q)
    (hle : ∀ x ∈ l, f x ≤ g x) {a : α} (ha : a ∈ l) (hlt : f a < g a) :
    sumQ l f < sumQ l g := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumQ]
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      have htail : sumQ xs f ≤ sumQ xs g :=
        sumQ_le_sumQ xs f g (fun y hy => hle y (List.mem_cons_of_mem a hy))
      exact lt_of_lt_of_le (add_lt_add_right hlt (sumQ xs f)) (add_le_add_left htail (g a))
    | inr hmem =>
      have hhead : f x ≤ g x := hle x (List.mem_cons_self ..)
      have htail : sumQ xs f < sumQ xs g :=
        ih (fun y hy => hle y (List.mem_cons_of_mem x hy)) hmem
      exact lt_of_le_of_lt (add_le_add_right hhead (sumQ xs f)) (add_lt_add_left htail (g x))

/-! ### Exact Weighted Variance Decomposition (Engine of Szemerédi Regularity) -/

theorem weighted_variance_decomp {α : Type} (l : List α) (w f : α → Q) (μ : Q) :
    sumQ l (fun x => w x * sq (f x - μ)) =
    sumQ l (fun x => w x * sq (f x)) - ofNat 2 * μ * sumQ l (fun x => w x * f x) +
    sq μ * sumQ l w := by
  have hexp : sumQ l (fun x => w x * sq (f x - μ)) =
      sumQ l (fun x => (w x * sq (f x) - ofNat 2 * μ * (w x * f x)) + sq μ * w x) := by
    apply sumQ_eq_of_eq
    intro x _
    rw [sq_sub, left_distrib, mul_sub]
    have h1 : w x * (ofNat 2 * f x * μ) = ofNat 2 * μ * (w x * f x) := by ac_rfl
    have h2 : w x * sq μ = sq μ * w x := mul_comm _ _
    rw [h1, h2]
  rw [hexp, sumQ_add, sumQ_sub, sumQ_mul_left, sumQ_mul_left]

theorem weighted_variance_exact {α : Type} (l : List α) (w f : α → Q)
    (hW : 0 < sumQ l w) :
    let W := sumQ l w
    let S := sumQ l (fun x => w x * f x)
    let μ := S / W
    sumQ l (fun x => w x * sq (f x)) = sq S / W + sumQ l (fun x => w x * sq (f x - μ)) := by
  intro W S μ
  have hWne : W ≠ 0 := ne_of_gt hW
  have hdec := weighted_variance_decomp l w f μ
  have h2 : ofNat 2 * μ * S = ofNat 2 * (sq S / W) := by
    show ofNat 2 * (S / W) * S = ofNat 2 * (S * S / W)
    rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
  have h3 : sq μ * W = sq S / W := by
    show (S / W) * (S / W) * W = S * S / W
    rw [mul_assoc, div_mul_cancel S hWne, div_mul_eq_mul_div]
  have h21 : ofNat 2 = (1 : Q) + 1 := by
    apply Quotient.sound
    show RawQ.equiv ⟨2, 1, Nat.zero_lt_one⟩ (RawQ.add ⟨1, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩)
    unfold RawQ.equiv RawQ.add; simp
  have hrhs : sumQ l (fun x => w x * sq (f x)) - ofNat 2 * (sq S / W) + sq S / W =
      sumQ l (fun x => w x * sq (f x)) - sq S / W := by
    rw [h21, right_distrib, one_mul]
    rw [sub_eq_add_neg, neg_add, ← add_assoc, add_assoc _ (-(sq S / W)), add_left_neg, add_zero, ← sub_eq_add_neg]
  change sumQ l (fun x => w x * sq (f x - μ)) =
    sumQ l (fun x => w x * sq (f x)) - ofNat 2 * μ * S + sq μ * W at hdec
  rw [h2, h3, hrhs] at hdec
  rw [hdec, add_comm, sub_add_cancel]

/-- Exact weighted Cauchy-Schwarz: refining never decreases mean-square energy. -/
theorem weighted_sq_ge {α : Type} (l : List α) (w f : α → Q)
    (hw : ∀ x ∈ l, 0 ≤ w x) (hW : 0 < sumQ l w) :
    sq (sumQ l (fun x => w x * f x)) / sumQ l w ≤ sumQ l (fun x => w x * sq (f x)) := by
  have hex := weighted_variance_exact l w f hW
  rw [hex]
  have hnn : 0 ≤ sumQ l (fun x => w x * sq (f x - sumQ l (fun y => w y * f y) / sumQ l w)) :=
    sumQ_nonneg l _ (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))
  have := add_le_add_left hnn (sq (sumQ l (fun x => w x * f x)) / sumQ l w)
  rw [add_zero] at this
  exact this

/-- Quantitative energy increment from any single deviating cell `a ∈ l`. -/
theorem weighted_sq_ge_add_mem {α : Type} (l : List α) (w f : α → Q)
    (hw : ∀ x ∈ l, 0 ≤ w x) (hW : 0 < sumQ l w) {a : α} (ha : a ∈ l) :
    sq (sumQ l (fun x => w x * f x)) / sumQ l w +
      w a * sq (f a - sumQ l (fun x => w x * f x) / sumQ l w) ≤
    sumQ l (fun x => w x * sq (f x)) := by
  have hex := weighted_variance_exact l w f hW
  rw [hex]
  apply add_le_add_left
  exact mem_le_sumQ_of_nonneg l (fun x => w x * sq (f x - sumQ l (fun y => w y * f y) / sumQ l w))
    (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)) ha

end Q
end Regularity
