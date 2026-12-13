/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ConvexGeom/QField.lean
  Choice-free exact rational ordered field Q, finite sums over Fin n,
  and skip-index combinatorics (`finSkip`).
  Init-only Lean 4.34.1: zero Mathlib, zero Real, zero Classical.choice, zero sorry.
-/

namespace ConvexGeom

/-- Unreduced rational representation with strictly positive denominator. -/
structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRaw

@[inline] def denInt (a : QRaw) : Int := (a.den : Int)

theorem denInt_pos (a : QRaw) : (0 : Int) < a.denInt := by
  unfold denInt
  have h := a.den_pos
  omega

theorem denInt_ne_zero (a : QRaw) : a.denInt ≠ 0 := by
  have h := a.denInt_pos
  omega

/-- Cross-multiplication equivalence relation on QRaw. -/
def Equiv (a b : QRaw) : Prop :=
  a.num * b.denInt = b.num * a.denInt

theorem equiv_refl (a : QRaw) : Equiv a a := rfl

theorem equiv_symm {a b : QRaw} (h : Equiv a b) : Equiv b a := h.symm

theorem equiv_trans {a b c : QRaw} (hab : Equiv a b) (hbc : Equiv b c) : Equiv a c := by
  unfold Equiv at *
  have hb : b.denInt ≠ 0 := b.denInt_ne_zero
  have h1 : (a.num * c.denInt) * b.denInt = (c.num * a.denInt) * b.denInt := by
    calc (a.num * c.denInt) * b.denInt
        = (a.num * b.denInt) * c.denInt := by ac_rfl
      _ = (b.num * a.denInt) * c.denInt := by rw [hab]
      _ = (b.num * c.denInt) * a.denInt := by ac_rfl
      _ = (c.num * b.denInt) * a.denInt := by rw [hbc]
      _ = (c.num * a.denInt) * b.denInt := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem mul_pos_iff_of_pos {x y p q : Int} (hp : 0 < p) (hq : 0 < q)
    (heq : x * q = y * p) : (0 < x ↔ 0 < y) := by
  constructor
  · intro hx
    have hxq : 0 < x * q := Int.mul_pos hx hq
    rw [heq] at hxq
    by_cases hy : 0 < y
    · exact hy
    · have hyle : y ≤ 0 := by omega
      have hmul : y * p ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hyle (by omega)
      omega
  · intro hy
    have hyp : 0 < y * p := Int.mul_pos hy hp
    rw [← heq] at hyp
    by_cases hx : 0 < x
    · exact hx
    · have hxle : x ≤ 0 := by omega
      have hmul : x * q ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hxle (by omega)
      omega

theorem mul_neg_iff_of_pos {x y p q : Int} (hp : 0 < p) (hq : 0 < q)
    (heq : x * q = y * p) : (x < 0 ↔ y < 0) := by
  have heq' : (-x) * q = (-y) * p := by
    rw [Int.neg_mul, Int.neg_mul, heq]
  have h := mul_pos_iff_of_pos hp hq heq'
  constructor
  · intro hx
    have : 0 < -y := h.mp (by omega)
    omega
  · intro hy
    have : 0 < -x := h.mpr (by omega)
    omega

theorem mul_lt_iff_of_pos {x y p : Int} (hp : 0 < p) :
    (x * p < y * p ↔ x < y) := by
  constructor
  · intro h
    by_cases hxy : x < y
    · exact hxy
    · have hsub : 0 ≤ (x - y) * p := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hsub
      omega
  · intro h
    have hsub : 0 < (y - x) * p := Int.mul_pos (by omega) hp
    rw [Int.sub_mul] at hsub
    omega

theorem mul_le_iff_of_pos {x y p : Int} (hp : 0 < p) :
    (x * p ≤ y * p ↔ x ≤ y) := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have hsub : 0 < (x - y) * p := Int.mul_pos (by omega) hp
      rw [Int.sub_mul] at hsub
      omega
  · intro h
    have hsub : 0 ≤ (y - x) * p := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hsub
    omega

def add (a b : QRaw) : QRaw :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRaw) : QRaw :=
  if h1 : 0 < a.num then
    ⟨a.denInt, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-a.denInt, (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

theorem add_equiv {a1 a2 b1 b2 : QRaw} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (add a1 b1) (add a2 b2) := by
  unfold Equiv add denInt at *
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  have t3 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
            (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have t4 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
            (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  rw [t1, t2, t3, t4, ha, hb]

theorem neg_equiv {a1 a2 : QRaw} (ha : Equiv a1 a2) : Equiv (neg a1) (neg a2) := by
  unfold Equiv neg denInt at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_equiv {a1 a2 b1 b2 : QRaw} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (mul a1 b1) (mul a2 b2) := by
  unfold Equiv mul denInt at *
  simp only [Int.natCast_mul]
  have t1 : (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int)) =
            (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
  have t2 : (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) =
            (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by ac_rfl
  rw [t1, t2, ha, hb]

theorem inv_equiv {a b : QRaw} (h : Equiv a b) : Equiv (inv a) (inv b) := by
  have hpos := mul_pos_iff_of_pos a.denInt_pos b.denInt_pos h
  have hneg := mul_neg_iff_of_pos a.denInt_pos b.denInt_pos h
  unfold inv
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := hpos.mp ha1
    simp only [ha1, hb1, dite_true]
    unfold Equiv denInt at *
    have hta : ((a.num.toNat : Nat) : Int) = a.num := by omega
    have htb : ((b.num.toNat : Nat) : Int) = b.num := by omega
    rw [hta, htb, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
    exact h.symm
  · have hb1 : ¬ (0 < b.num) := fun hb => ha1 (hpos.mpr hb)
    simp only [ha1, hb1, dite_false]
    by_cases ha2 : a.num < 0
    · have hb2 : b.num < 0 := hneg.mp ha2
      simp only [ha2, hb2, dite_true]
      unfold Equiv denInt at *
      have hta : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
      have htb : (((-b.num).toNat : Nat) : Int) = -b.num := by omega
      rw [hta, htb, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
      exact h.symm
    · have hb2 : ¬ (b.num < 0) := fun hb => ha2 (hneg.mpr hb)
      simp only [ha2, hb2, dite_false]
      rfl

theorem beq_equiv {a1 a2 b1 b2 : QRaw} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    decide (a1.num * b1.denInt = b1.num * a1.denInt) =
    decide (a2.num * b2.denInt = b2.num * a2.denInt) := by
  by_cases h1 : a1.num * b1.denInt = b1.num * a1.denInt
  · have h2 : a2.num * b2.denInt = b2.num * a2.denInt :=
      equiv_trans (equiv_symm ha) (equiv_trans h1 hb)
    simp [h1, h2]
  · have h2 : ¬ (a2.num * b2.denInt = b2.num * a2.denInt) := fun hc =>
      h1 (equiv_trans ha (equiv_trans hc (equiv_symm hb)))
    simp [h1, h2]

theorem lt_equiv_iff {a1 a2 b1 b2 : QRaw} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    (a1.num * b1.denInt < b1.num * a1.denInt) ↔ (a2.num * b2.denInt < b2.num * a2.denInt) := by
  have hp1 : 0 < a2.denInt * b2.denInt := Int.mul_pos a2.denInt_pos b2.denInt_pos
  have hp2 : 0 < a1.denInt * b1.denInt := Int.mul_pos a1.denInt_pos b1.denInt_pos
  have hl : (a1.num * b1.denInt) * (a2.denInt * b2.denInt) =
            (a2.num * b2.denInt) * (a1.denInt * b1.denInt) := by
    unfold Equiv at ha
    calc (a1.num * b1.denInt) * (a2.denInt * b2.denInt)
        = (a1.num * a2.denInt) * (b1.denInt * b2.denInt) := by ac_rfl
      _ = (a2.num * a1.denInt) * (b1.denInt * b2.denInt) := by rw [ha]
      _ = (a2.num * b2.denInt) * (a1.denInt * b1.denInt) := by ac_rfl
  have hr : (b1.num * a1.denInt) * (a2.denInt * b2.denInt) =
            (b2.num * a2.denInt) * (a1.denInt * b1.denInt) := by
    unfold Equiv at hb
    calc (b1.num * a1.denInt) * (a2.denInt * b2.denInt)
        = (b1.num * b2.denInt) * (a1.denInt * a2.denInt) := by ac_rfl
      _ = (b2.num * b1.denInt) * (a1.denInt * a2.denInt) := by rw [hb]
      _ = (b2.num * a2.denInt) * (a1.denInt * b1.denInt) := by ac_rfl
  rw [← mul_lt_iff_of_pos hp1, hl, hr, mul_lt_iff_of_pos hp2]

theorem le_equiv_iff {a1 a2 b1 b2 : QRaw} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    (a1.num * b1.denInt ≤ b1.num * a1.denInt) ↔ (a2.num * b2.denInt ≤ b2.num * a2.denInt) := by
  have hp1 : 0 < a2.denInt * b2.denInt := Int.mul_pos a2.denInt_pos b2.denInt_pos
  have hp2 : 0 < a1.denInt * b1.denInt := Int.mul_pos a1.denInt_pos b1.denInt_pos
  have hl : (a1.num * b1.denInt) * (a2.denInt * b2.denInt) =
            (a2.num * b2.denInt) * (a1.denInt * b1.denInt) := by
    unfold Equiv at ha
    calc (a1.num * b1.denInt) * (a2.denInt * b2.denInt)
        = (a1.num * a2.denInt) * (b1.denInt * b2.denInt) := by ac_rfl
      _ = (a2.num * a1.denInt) * (b1.denInt * b2.denInt) := by rw [ha]
      _ = (a2.num * b2.denInt) * (a1.denInt * b1.denInt) := by ac_rfl
  have hr : (b1.num * a1.denInt) * (a2.denInt * b2.denInt) =
            (b2.num * a2.denInt) * (a1.denInt * b1.denInt) := by
    unfold Equiv at hb
    calc (b1.num * a1.denInt) * (a2.denInt * b2.denInt)
        = (b1.num * b2.denInt) * (a1.denInt * a2.denInt) := by ac_rfl
      _ = (b2.num * b1.denInt) * (a1.denInt * a2.denInt) := by rw [hb]
      _ = (b2.num * a2.denInt) * (a1.denInt * b1.denInt) := by ac_rfl
  rw [← mul_le_iff_of_pos hp1, hl, hr, mul_le_iff_of_pos hp2]

end QRaw

/-- Exact rational numbers defined as a choice-free quotient of integer/positive-nat pairs. -/
def Q : Type := Quot QRaw.Equiv

namespace Q

def mk (a : QRaw) : Q := Quot.mk QRaw.Equiv a

/-- Choice-free binary lifting out of `Q`. -/
def lift₂ {γ : Sort u} (f : QRaw → QRaw → γ)
    (h1 : ∀ a1 a2 b, QRaw.Equiv a1 a2 → f a1 b = f a2 b)
    (h2 : ∀ a b1 b2, QRaw.Equiv b1 b2 → f a b1 = f a b2)
    (x y : Q) : γ :=
  Quot.liftOn x
    (fun a => Quot.liftOn y (fun b => f a b) (fun b1 b2 hb => h2 a b1 b2 hb))
    (fun a1 a2 ha =>
      Quot.ind (β := fun z => Quot.liftOn z (fun b => f a1 b) (h2 a1) = Quot.liftOn z (fun b => f a2 b) (h2 a2))
        (fun b => h1 a1 a2 b ha) y)

/-- Induction principles specialized to `Q` and `Q.mk`. -/
@[elab_as_elim]
theorem ind {P : Q → Prop} (h : ∀ a : QRaw, P (mk a)) (x : Q) : P x :=
  Quot.ind h x

@[elab_as_elim]
theorem ind₂ {P : Q → Q → Prop} (h : ∀ a b : QRaw, P (mk a) (mk b)) (x y : Q) : P x y := by
  induction x using ind with
  | h a =>
    induction y using ind with
    | h b => exact h a b

@[elab_as_elim]
theorem ind₃ {P : Q → Q → Q → Prop} (h : ∀ a b c : QRaw, P (mk a) (mk b) (mk c))
    (x y z : Q) : P x y z := by
  induction x using ind with
  | h a =>
    induction y using ind with
    | h b =>
      induction z using ind with
      | h c => exact h a b c

def ofInt (n : Int) : Q := mk ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ofInt (n : Int)
def mkFrac (num : Int) (den : Nat) (h : 0 < den) : Q := mk ⟨num, den, h⟩

instance : OfNat Q n where
  ofNat := ofNat n

theorem zero_def : (0 : Q) = mk ⟨0, 1, Nat.zero_lt_one⟩ := rfl
theorem one_def : (1 : Q) = mk ⟨1, 1, Nat.zero_lt_one⟩ := rfl

def add (x y : Q) : Q :=
  lift₂ (fun a b => mk (QRaw.add a b))
    (fun _ _ _ ha => Quot.sound (QRaw.add_equiv ha (QRaw.equiv_refl _)))
    (fun _ _ _ hb => Quot.sound (QRaw.add_equiv (QRaw.equiv_refl _) hb))
    x y

def neg (x : Q) : Q :=
  Quot.liftOn x (fun a => mk (QRaw.neg a))
    (fun _ _ ha => Quot.sound (QRaw.neg_equiv ha))

def sub (x y : Q) : Q := add x (neg y)

def mul (x y : Q) : Q :=
  lift₂ (fun a b => mk (QRaw.mul a b))
    (fun _ _ _ ha => Quot.sound (QRaw.mul_equiv ha (QRaw.equiv_refl _)))
    (fun _ _ _ hb => Quot.sound (QRaw.mul_equiv (QRaw.equiv_refl _) hb))
    x y

def inv (x : Q) : Q :=
  Quot.liftOn x (fun a => mk (QRaw.inv a))
    (fun _ _ ha => Quot.sound (QRaw.inv_equiv ha))

def div (x y : Q) : Q := mul x (inv y)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def beq (x y : Q) : Bool :=
  lift₂ (fun a b => decide (a.num * b.denInt = b.num * a.denInt))
    (fun _ _ _ ha => QRaw.beq_equiv ha (QRaw.equiv_refl _))
    (fun _ _ _ hb => QRaw.beq_equiv (QRaw.equiv_refl _) hb)
    x y

def blt (x y : Q) : Bool :=
  lift₂ (fun a b => decide (a.num * b.denInt < b.num * a.denInt))
    (fun a1 a2 b ha => by
      have h := QRaw.lt_equiv_iff ha (QRaw.equiv_refl b)
      by_cases h1 : a1.num * b.denInt < b.num * a1.denInt
      · simp [h1, h.mp h1]
      · simp [h1, mt h.mpr h1])
    (fun a b1 b2 hb => by
      have h := QRaw.lt_equiv_iff (QRaw.equiv_refl a) hb
      by_cases h1 : a.num * b1.denInt < b1.num * a.denInt
      · simp [h1, h.mp h1]
      · simp [h1, mt h.mpr h1])
    x y

def ble (x y : Q) : Bool :=
  lift₂ (fun a b => decide (a.num * b.denInt ≤ b.num * a.denInt))
    (fun a1 a2 b ha => by
      have h := QRaw.le_equiv_iff ha (QRaw.equiv_refl b)
      by_cases h1 : a1.num * b.denInt ≤ b.num * a1.denInt
      · simp [h1, h.mp h1]
      · simp [h1, mt h.mpr h1])
    (fun a b1 b2 hb => by
      have h := QRaw.le_equiv_iff (QRaw.equiv_refl a) hb
      by_cases h1 : a.num * b1.denInt ≤ b1.num * a.denInt
      · simp [h1, h.mp h1]
      · simp [h1, mt h.mpr h1])
    x y

instance : LT Q := ⟨fun x y => blt x y = true⟩
instance : LE Q := ⟨fun x y => ble x y = true⟩

instance (x y : Q) : Decidable (x < y) := inferInstanceAs (Decidable (blt x y = true))
instance (x y : Q) : Decidable (x ≤ y) := inferInstanceAs (Decidable (ble x y = true))

theorem beq_refl (x : Q) : beq x x = true := by
  induction x using ind with
  | h a =>
    change decide (a.num * a.denInt = a.num * a.denInt) = true
    simp

theorem eq_of_beq_true {x y : Q} (h : beq x y = true) : x = y := by
  induction x, y using ind₂ with
  | h a b =>
    change decide (a.num * b.denInt = b.num * a.denInt) = true at h
    have heq : a.num * b.denInt = b.num * a.denInt := of_decide_eq_true h
    exact Quot.sound heq

theorem beq_true_iff_eq (x y : Q) : beq x y = true ↔ x = y :=
  ⟨eq_of_beq_true, fun h => h ▸ beq_refl x⟩

instance : DecidableEq Q := fun x y =>
  if h : beq x y = true then isTrue (eq_of_beq_true h)
  else isFalse (fun heq => h ((beq_true_iff_eq x y).mpr heq))

theorem mk_eq_iff (a b : QRaw) : mk a = mk b ↔ a.num * b.denInt = b.num * a.denInt := by
  rw [← beq_true_iff_eq]
  change decide (a.num * b.denInt = b.num * a.denInt) = true ↔ _
  exact decide_eq_true_iff

theorem mk_lt_iff (a b : QRaw) : mk a < mk b ↔ a.num * b.denInt < b.num * a.denInt := by
  change decide (a.num * b.denInt < b.num * a.denInt) = true ↔ _
  exact decide_eq_true_iff

theorem mk_le_iff (a b : QRaw) : mk a ≤ mk b ↔ a.num * b.denInt ≤ b.num * a.denInt := by
  change decide (a.num * b.denInt ≤ b.num * a.denInt) = true ↔ _
  exact decide_eq_true_iff

theorem mk_add (a b : QRaw) : mk a + mk b = mk (QRaw.add a b) := rfl
theorem mk_neg (a : QRaw) : -(mk a) = mk (QRaw.neg a) := rfl
theorem mk_mul (a b : QRaw) : mk a * mk b = mk (QRaw.mul a b) := rfl
theorem mk_inv (a : QRaw) : inv (mk a) = mk (QRaw.inv a) := rfl
theorem sub_eq_add_neg (x y : Q) : x - y = x + -y := rfl
theorem div_eq_mul_inv (x y : Q) : x / y = x * inv y := rfl

-- Ring axioms
theorem add_comm (x y : Q) : x + y = y + x := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_add, mk_add, mk_eq_iff]
    unfold QRaw.add QRaw.denInt
    simp only [Int.natCast_mul]
    rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) := by
  induction x, y, z using ind₃ with
  | h a b c =>
    rw [mk_add, mk_add, mk_add, mk_add, mk_eq_iff]
    unfold QRaw.add QRaw.denInt
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      ac_rfl
    have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      ac_rfl
    have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      ac_rfl
    rw [Int.add_assoc, h1, h2, h3]

theorem zero_add (x : Q) : 0 + x = x := by
  induction x using ind with
  | h a =>
    rw [zero_def, mk_add, mk_eq_iff]
    unfold QRaw.add QRaw.denInt
    simp

theorem add_zero (x : Q) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + -x = 0 := by
  induction x using ind with
  | h a =>
    rw [mk_neg, mk_add, zero_def, mk_eq_iff]
    unfold QRaw.add QRaw.neg QRaw.denInt
    simp only [Int.neg_mul, Int.zero_mul]
    omega

theorem neg_add_cancel (x : Q) : -x + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_self (x : Q) : x - x = 0 := add_neg_cancel x

theorem neg_zero : -(0 : Q) = 0 := by
  rw [zero_def, mk_neg, mk_eq_iff]
  unfold QRaw.neg QRaw.denInt
  simp

theorem sub_zero (x : Q) : x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (x : Q) : 0 - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : Q) : -(-x) = x := by
  induction x using ind with
  | h a =>
    rw [mk_neg, mk_neg, mk_eq_iff]
    unfold QRaw.neg QRaw.denInt
    simp

theorem neg_add (x y : Q) : -(x + y) = -x + -y := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_add, mk_neg, mk_neg, mk_neg, mk_add, mk_eq_iff]
    unfold QRaw.add QRaw.neg QRaw.denInt
    simp only [Int.natCast_mul, Int.neg_add, Int.neg_mul]

theorem neg_sub (x y : Q) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem add_sub_cancel (x y : Q) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (x y : Q) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem mul_comm (x y : Q) : x * y = y * x := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_mul, mk_mul, mk_eq_iff]
    unfold QRaw.mul QRaw.denInt
    simp only [Int.natCast_mul]
    rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) := by
  induction x, y, z using ind₃ with
  | h a b c =>
    rw [mk_mul, mk_mul, mk_mul, mk_mul, mk_eq_iff]
    unfold QRaw.mul QRaw.denInt
    simp only [Int.natCast_mul, Int.mul_assoc]

theorem one_mul (x : Q) : 1 * x = x := by
  induction x using ind with
  | h a =>
    rw [one_def, mk_mul, mk_eq_iff]
    unfold QRaw.mul QRaw.denInt
    simp

theorem mul_one (x : Q) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : 0 * x = 0 := by
  induction x using ind with
  | h a =>
    rw [zero_def, mk_mul, mk_eq_iff]
    unfold QRaw.mul QRaw.denInt
    simp

theorem mul_zero (x : Q) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x, y, z using ind₃ with
  | h a b c =>
    rw [mk_add, mk_mul, mk_mul, mk_mul, mk_add, mk_eq_iff]
    unfold QRaw.add QRaw.mul QRaw.denInt
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_neg, mk_mul, mk_mul, mk_neg, mk_eq_iff]
    unfold QRaw.mul QRaw.neg QRaw.denInt
    simp only [Int.neg_mul]

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (x y : Q) : (-x) * (-y) = x * y := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

-- Field axioms
theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  rw [zero_def, one_def, mk_eq_iff] at h
  unfold QRaw.denInt at h
  simp at h

theorem mk_eq_zero_iff (a : QRaw) : mk a = 0 ↔ a.num = 0 := by
  rw [zero_def, mk_eq_iff]
  unfold QRaw.denInt
  simp

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using ind with
  | h a =>
    have hne : a.num ≠ 0 := by
      intro h0
      exact hx ((mk_eq_zero_iff a).mpr h0)
    rw [mk_inv, mk_mul, one_def, mk_eq_iff]
    unfold QRaw.inv
    by_cases h1 : 0 < a.num
    · simp only [h1, dite_true]
      unfold QRaw.mul QRaw.denInt
      simp only [Int.natCast_mul]
      have hto : ((a.num.toNat : Nat) : Int) = a.num := by omega
      rw [hto]
      change a.num * (a.den : Int) * 1 = 1 * ((a.den : Int) * a.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, dite_false, dite_true]
      unfold QRaw.mul QRaw.denInt
      simp only [Int.natCast_mul]
      have hto : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
      rw [hto]
      change a.num * -(a.den : Int) * 1 = 1 * ((a.den : Int) * -a.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {x : Q} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_mul_cancel (x : Q) {y : Q} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel (x : Q) {y : Q} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hy, mul_one]

theorem mul_div_assoc (x y z : Q) : (x * y) / z = x * (y / z) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_self {x : Q} (hx : x ≠ 0) : x / x = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hx]

theorem zero_div (x : Q) : 0 / x = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem div_one (x : Q) : x / 1 = x := by
  have h1 : inv (1 : Q) = 1 := by
    have := one_mul (inv (1 : Q))
    rw [mul_inv_cancel zero_ne_one.symm] at this
    exact this.symm
  rw [div_eq_mul_inv, h1, mul_one]

theorem add_div (x y z : Q) : (x + y) / z = x / z + y / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem sub_div (x y z : Q) : (x - y) / z = x / z - y / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem neg_div (x y : Q) : (-x) / y = -(x / y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem eq_zero_of_mul_eq_zero {x y : Q} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have := congrArg (inv x * ·) h
    simp only [← mul_assoc, inv_mul_cancel hx, one_mul, mul_zero] at this
    exact this

theorem mul_ne_zero {x y : Q} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  cases eq_zero_of_mul_eq_zero h with
  | inl h1 => exact hx h1
  | inr h2 => exact hy h2

theorem inv_ne_zero {x : Q} (hx : x ≠ 0) : inv x ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel hx
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

-- Order axioms
theorem lt_irrefl (x : Q) : ¬ (x < x) := by
  induction x using ind with
  | h a =>
    intro h
    rw [mk_lt_iff] at h
    omega

theorem ne_of_lt {x y : Q} (h : x < y) : x ≠ y := by
  intro heq
  subst heq
  exact lt_irrefl x h

theorem ne_of_gt {x y : Q} (h : y < x) : x ≠ y := (ne_of_lt h).symm

theorem le_refl (x : Q) : x ≤ x := by
  induction x using ind with
  | h a =>
    rw [mk_le_iff]
    omega

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_lt_iff] at h
    rw [mk_le_iff]
    omega

theorem lt_trans {x y z : Q} (hxy : x < y) (hyz : y < z) : x < z := by
  induction x, y, z using ind₃ with
  | h a b c =>
    rw [mk_lt_iff] at hxy hyz ⊢
    have hb := b.denInt_pos
    have hc := c.denInt_pos
    have ha := a.denInt_pos
    have m1 : (a.num * b.denInt) * c.denInt < (b.num * a.denInt) * c.denInt :=
      (QRaw.mul_lt_iff_of_pos hc).mpr hxy
    have m2 : (b.num * c.denInt) * a.denInt < (c.num * b.denInt) * a.denInt :=
      (QRaw.mul_lt_iff_of_pos ha).mpr hyz
    have eq1 : (a.num * c.denInt) * b.denInt = (a.num * b.denInt) * c.denInt := by ac_rfl
    have eq2 : (b.num * a.denInt) * c.denInt = (b.num * c.denInt) * a.denInt := by ac_rfl
    have eq3 : (c.num * a.denInt) * b.denInt = (c.num * b.denInt) * a.denInt := by ac_rfl
    rw [← QRaw.mul_lt_iff_of_pos hb, eq1, eq3]
    omega

theorem le_trans {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x, y, z using ind₃ with
  | h a b c =>
    rw [mk_le_iff] at hxy hyz ⊢
    have hb := b.denInt_pos
    have hc := c.denInt_pos
    have ha := a.denInt_pos
    have m1 : (a.num * b.denInt) * c.denInt ≤ (b.num * a.denInt) * c.denInt :=
      (QRaw.mul_le_iff_of_pos hc).mpr hxy
    have m2 : (b.num * c.denInt) * a.denInt ≤ (c.num * b.denInt) * a.denInt :=
      (QRaw.mul_le_iff_of_pos ha).mpr hyz
    have eq1 : (a.num * c.denInt) * b.denInt = (a.num * b.denInt) * c.denInt := by ac_rfl
    have eq2 : (b.num * a.denInt) * c.denInt = (b.num * c.denInt) * a.denInt := by ac_rfl
    have eq3 : (c.num * a.denInt) * b.denInt = (c.num * b.denInt) * a.denInt := by ac_rfl
    rw [← QRaw.mul_le_iff_of_pos hb, eq1, eq3]
    omega

theorem le_antisymm {x y : Q} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_le_iff] at hxy hyx
    rw [mk_eq_iff]
    omega

theorem lt_of_le_of_lt {x y z : Q} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  by_cases heq : x = y
  · exact heq ▸ hyz
  · refine lt_trans ?_ hyz
    induction x, y using ind₂ with
    | h a b =>
      rw [mk_le_iff] at hxy
      rw [mk_lt_iff]
      have hne : a.num * b.denInt ≠ b.num * a.denInt := fun h => heq ((mk_eq_iff a b).mpr h)
      omega

theorem lt_of_lt_of_le {x y z : Q} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  by_cases heq : y = z
  · exact heq ▸ hxy
  · refine lt_trans hxy ?_
    induction y, z using ind₂ with
    | h a b =>
      rw [mk_le_iff] at hyz
      rw [mk_lt_iff]
      have hne : a.num * b.denInt ≠ b.num * a.denInt := fun h => heq ((mk_eq_iff a b).mpr h)
      omega

theorem lt_trichotomy (x y : Q) : x < y ∨ x = y ∨ y < x := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_lt_iff, mk_eq_iff, mk_lt_iff]
    by_cases h1 : a.num * b.denInt < b.num * a.denInt
    · exact Or.inl h1
    · by_cases h2 : a.num * b.denInt = b.num * a.denInt
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by omega))

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl (le_of_lt h)
  · exact Or.inl (h ▸ le_refl x)
  · exact Or.inr (le_of_lt h)

theorem not_lt {x y : Q} : ¬ (x < y) ↔ y ≤ x := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_lt_iff, mk_le_iff]
    exact Int.not_lt

theorem not_le {x y : Q} : ¬ (x ≤ y) ↔ y < x := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_le_iff, mk_lt_iff]
    exact Int.not_le

theorem lt_of_le_of_ne {x y : Q} (h1 : x ≤ y) (h2 : x ≠ y) : x < y := by
  rcases lt_trichotomy x y with h | h | h
  · exact h
  · exact False.elim (h2 h)
  · exact False.elim ((not_lt.mpr h1) h)

theorem zero_lt_one : (0 : Q) < 1 := by
  rw [zero_def, one_def, mk_lt_iff]
  unfold QRaw.denInt
  simp

theorem mk_pos_iff (a : QRaw) : 0 < mk a ↔ 0 < a.num := by
  rw [zero_def, mk_lt_iff]
  unfold QRaw.denInt
  simp

theorem mk_nonneg_iff (a : QRaw) : 0 ≤ mk a ↔ 0 ≤ a.num := by
  rw [zero_def, mk_le_iff]
  unfold QRaw.denInt
  simp

theorem mk_neg_iff (a : QRaw) : mk a < 0 ↔ a.num < 0 := by
  rw [zero_def, mk_lt_iff]
  unfold QRaw.denInt
  simp

-- Ordered ring operations
theorem add_lt_add_left {x y : Q} (h : x < y) (z : Q) : z + x < z + y := by
  induction x, y, z using ind₃ with
  | h a b c =>
    rw [mk_add, mk_add, mk_lt_iff]
    rw [mk_lt_iff] at h
    unfold QRaw.add QRaw.denInt at *
    simp only [Int.natCast_mul, Int.add_mul]
    have hc2 : 0 < (c.den : Int) * (c.den : Int) := Int.mul_pos c.denInt_pos c.denInt_pos
    have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) <
              (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
      (QRaw.mul_lt_iff_of_pos hc2).mpr h
    have eq1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
               c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
    have eq2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
               (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    have eq3 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
               (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    rw [eq1, eq2, eq3]
    omega

theorem add_lt_add_right {x y : Q} (h : x < y) (z : Q) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_lt_add_left h z

theorem add_le_add_left {x y : Q} (h : x ≤ y) (z : Q) : z + x ≤ z + y := by
  by_cases heq : x = y
  · exact heq ▸ le_refl _
  · exact le_of_lt (add_lt_add_left (lt_of_le_of_ne h heq) z)

theorem add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_left h z

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  have := add_lt_add hx hy
  rwa [add_zero] at this

theorem add_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have := add_le_add hx hy
  rwa [add_zero] at this

theorem add_pos_of_pos_of_nonneg {x y : Q} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have h1 : 0 + 0 < x + 0 := add_lt_add_right hx 0
  have h2 : x + 0 ≤ x + y := add_le_add_left hy x
  have h3 := lt_of_lt_of_le h1 h2
  rwa [add_zero] at h3

theorem add_pos_of_nonneg_of_pos {x y : Q} (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hy hx

theorem sub_pos {x y : Q} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    have := add_lt_add_right h y
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := add_lt_add_right h (-y)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem sub_nonneg {x y : Q} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := add_le_add_right h y
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := add_le_add_right h (-y)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem neg_pos {x : Q} : 0 < -x ↔ x < 0 := by
  have h := @sub_pos 0 x
  rwa [zero_sub] at h

theorem neg_nonneg {x : Q} : 0 ≤ -x ↔ x ≤ 0 := by
  have h := @sub_nonneg 0 x
  rwa [zero_sub] at h

theorem neg_lt_neg {x y : Q} (h : x < y) : -y < -x := by
  have h1 : 0 < y - x := sub_pos.mpr h
  have h2 : (-x) - (-y) = y - x := by
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  exact sub_pos.mp (h2.symm ▸ h1)

theorem neg_le_neg {x y : Q} (h : x ≤ y) : -y ≤ -x := by
  have h1 : 0 ≤ y - x := sub_nonneg.mpr h
  have h2 : (-x) - (-y) = y - x := by
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mp (h2.symm ▸ h1)

theorem mul_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_mul, mk_pos_iff]
    rw [mk_pos_iff] at hx hy
    exact Int.mul_pos hx hy

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x, y using ind₂ with
  | h a b =>
    rw [mk_mul, mk_nonneg_iff]
    rw [mk_nonneg_iff] at hx hy
    exact Int.mul_nonneg hx hy

theorem mul_nonpos_of_nonneg_of_nonpos {x y : Q} (hx : 0 ≤ x) (hy : y ≤ 0) : x * y ≤ 0 := by
  have h := mul_nonneg hx (neg_nonneg.mpr hy)
  rw [mul_neg] at h
  exact neg_nonneg.mp h

theorem mul_lt_mul_of_pos_left {x y z : Q} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  have h1 : 0 < z * (y - x) := mul_pos hz (sub_pos.mpr h)
  rw [mul_sub] at h1
  exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {x y z : Q} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_lt_mul_of_pos_left h hz

theorem mul_le_mul_of_nonneg_left {x y z : Q} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  have h1 : 0 ≤ z * (y - x) := mul_nonneg hz (sub_nonneg.mpr h)
  rw [mul_sub] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {x y z : Q} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_le_mul_of_nonneg_left h hz

theorem le_of_mul_le_mul_left {x y z : Q} (h : z * x ≤ z * y) (hz : 0 < z) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := not_le.mp hxy
    have hmul : z * y < z * x := mul_lt_mul_of_pos_left hlt hz
    exact False.elim ((not_lt.mpr h) hmul)

theorem lt_of_mul_lt_mul_left {x y z : Q} (h : z * x < z * y) (hz : 0 < z) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hle : y ≤ x := not_lt.mp hxy
    have hmul : z * y ≤ z * x := mul_le_mul_of_nonneg_left hle (le_of_lt hz)
    exact False.elim ((not_lt.mpr hmul) h)

theorem inv_pos {x : Q} (hx : 0 < x) : 0 < inv x := by
  by_cases hi : 0 < inv x
  · exact hi
  · have hle : inv x ≤ 0 := not_lt.mp hi
    have hmul : x * inv x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx) hle
    rw [mul_inv_cancel (ne_of_gt hx)] at hmul
    exact False.elim ((not_lt.mpr hmul) zero_lt_one)

theorem div_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [div_eq_mul_inv]
  exact mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y := by
  rw [div_eq_mul_inv]
  exact mul_nonneg hx (le_of_lt (inv_pos hy))

theorem div_le_iff {x y z : Q} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel x (ne_of_gt hz)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one, ← div_eq_mul_inv] at this
    exact this

theorem le_div_iff {x y z : Q} (hz : 0 < z) : x ≤ y / z ↔ x * z ≤ y := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel y (ne_of_gt hz)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one, ← div_eq_mul_inv] at this
    exact this

theorem le_div_iff_neg {x y z : Q} (hz : z < 0) : x ≤ y / z ↔ y ≤ x * z := by
  have hnz : 0 < -z := neg_pos.mpr hz
  have hdiv : y / z = (-y) / (-z) := by
    have h1 : (-y) / (-z) * z = y := by
      have h2 : (-y) / (-z) * (-z) = -y := div_mul_cancel (-y) (ne_of_gt hnz)
      rw [mul_neg] at h2
      have h3 := congrArg (- ·) h2
      simpa only [neg_neg] using h3
    have hne : z ≠ 0 := ne_of_lt hz
    calc y / z = (((-y) / (-z)) * z) / z := by rw [h1]
      _ = (-y) / (-z) := mul_div_cancel _ hne
  rw [hdiv, le_div_iff hnz, mul_neg]
  constructor
  · intro h
    have := neg_le_neg h
    rwa [neg_neg, neg_neg] at this
  · intro h
    exact neg_le_neg h

theorem div_le_iff_neg {x y z : Q} (hz : z < 0) : x / z ≤ y ↔ y * z ≤ x := by
  have h := @le_div_iff_neg (-y) (-x) z hz
  have hneg : (-x) / z = -(x / z) := neg_div x z
  rw [hneg, neg_mul] at h
  constructor
  · intro h1
    have h2 : -y ≤ -(x / z) := neg_le_neg h1
    have h3 : -x ≤ -(y * z) := h.mp h2
    have h4 := neg_le_neg h3
    rwa [neg_neg, neg_neg] at h4
  · intro h1
    have h2 : -x ≤ -(y * z) := neg_le_neg h1
    have h3 : -y ≤ -(x / z) := h.mpr h2
    have h4 := neg_le_neg h3
    rwa [neg_neg, neg_neg] at h4

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat ofInt
  rw [mk_add, mk_eq_iff]
  unfold QRaw.add QRaw.denInt
  simp

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n := by
  unfold ofNat ofInt
  rw [mk_pos_iff]
  simp
  omega

-- ============================================================================
-- Skip-index injection `finSkip : Fin (n + 1) → Fin n → Fin (n + 1)`
-- ============================================================================

/-- Skip-index order-preserving injection `Fin n → Fin (n + 1)` omitting `p`. -/
def finSkip {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem finSkip_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) : finSkip p j ≠ p := by
  unfold finSkip
  split <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega

theorem finSkip_inj {n : Nat} (p : Fin (n + 1)) {j1 j2 : Fin n}
    (h : finSkip p j1 = finSkip p j2) : j1 = j2 := by
  unfold finSkip at h
  split at h <;> split at h <;> apply Fin.ext <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega

/-- Every `k ≠ p` in `Fin (n + 1)` is in the image of `finSkip p`. -/
def finUnskip {n : Nat} (p k : Fin (n + 1)) (hne : k ≠ p) : Fin n :=
  if h : k.val < p.val then ⟨k.val, by omega⟩
  else ⟨k.val - 1, by
    have hval : k.val ≠ p.val := fun he => hne (Fin.ext he)
    omega⟩

theorem finSkip_finUnskip {n : Nat} (p k : Fin (n + 1)) (hne : k ≠ p) :
    finSkip p (finUnskip p k hne) = k := by
  have hval : k.val ≠ p.val := fun he => hne (Fin.ext he)
  unfold finUnskip
  by_cases h : k.val < p.val
  · simp only [h, dite_true]
    unfold finSkip
    simp only [h, dite_true]
  · simp only [h, dite_false]
    unfold finSkip
    have hge : ¬ (k.val - 1 < p.val) := by omega
    simp only [hge, dite_false]
    apply Fin.ext
    simp
    omega

theorem finSkip_last {n : Nat} (j : Fin n) :
    finSkip (Fin.last n) j = j.castSucc := by
  unfold finSkip
  simp [j.isLt]
  rfl

theorem finSkip_castSucc_castSucc {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    finSkip p.castSucc j.castSucc = (finSkip p j).castSucc := by
  unfold finSkip
  simp only [Fin.val_castSucc]
  split <;> rfl

theorem finSkip_castSucc_last {n : Nat} (p : Fin (n + 1)) :
    finSkip p.castSucc (Fin.last n) = Fin.last (n + 1) := by
  unfold finSkip
  simp only [Fin.val_last, Fin.val_castSucc]
  have hge : ¬ (n < p.val) := by omega
  simp [hge]
  rfl

-- ============================================================================
-- Constructive finite sums over Fin n
-- ============================================================================

/-- Finite sum over `Fin n` defined by recursion on `n` (choice-free). -/
def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero_dim (f : Fin 0 → Q) : sumFin f = 0 := rfl

theorem sumFin_succ_last {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ_last, ih, add_zero]

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ_last, sumFin_succ_last, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero =>
    change (0 : Q) = 0 + 0
    rw [add_zero]
  | succ n ih =>
    rw [sumFin_succ_last, sumFin_succ_last, sumFin_succ_last, ih]
    rw [add_assoc, ← add_assoc (sumFin (fun i : Fin n => g i.castSucc)),
        add_comm (sumFin (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        add_assoc, add_assoc]

theorem sumFin_neg {n : Nat} (f : Fin n → Q) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
    rw [sumFin_succ_last, sumFin_succ_last, ih, neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  simp only [sub_eq_add_neg, sumFin_add, sumFin_neg]

theorem sumFin_const_mul {n : Nat} (c : Q) (f : Fin n → Q) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih =>
    rw [sumFin_succ_last, sumFin_succ_last, ih, left_distrib]

theorem sumFin_mul_const {n : Nat} (f : Fin n → Q) (c : Q) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih =>
    rw [sumFin_succ_last, sumFin_succ_last, ih, right_distrib]

theorem sumFin_div_const {n : Nat} (f : Fin n → Q) (c : Q) :
    sumFin (fun i => f i / c) = sumFin f / c := by
  simp only [div_eq_mul_inv, sumFin_mul_const]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero_dim]
    exact (sumFin_zero n).symm
  | succ m ih =>
    rw [sumFin_succ_last, ih]
    rw [← sumFin_add]
    exact sumFin_congr (fun j => (sumFin_succ_last (fun i => f i j)).symm)

theorem sumFin_succ_first {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin f = f 0 + sumFin (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    change 0 + f 0 = f 0 + 0
    rw [zero_add, add_zero]
  | succ n ih =>
    rw [sumFin_succ_last]
    have h1 := ih (fun i : Fin (n + 1) => f i.castSucc)
    rw [h1, add_assoc]
    rfl

/-- Choice-free case split on `Fin (n + 1)` into `Fin.last n` and `i.castSucc`. -/
@[elab_as_elim]
def finLastCases {n : Nat} {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (cast : ∀ i : Fin n, motive i.castSucc) (i : Fin (n + 1)) : motive i :=
  if h : i.val < n then
    (Fin.ext rfl : (⟨i.val, h⟩ : Fin n).castSucc = i) ▸ cast ⟨i.val, h⟩
  else
    (Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.lt_succ_iff.mp i.isLt)) : Fin.last n = i) ▸ last

theorem finLastCases_castSucc {n : Nat} {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (cast : ∀ i : Fin n, motive i.castSucc) (i : Fin n) :
    finLastCases last cast i.castSucc = cast i := by
  unfold finLastCases
  simp only [Fin.val_castSucc, i.isLt, dite_true]

theorem finLastCases_last {n : Nat} {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (cast : ∀ i : Fin n, motive i.castSucc) :
    finLastCases last cast (Fin.last n) = last := by
  unfold finLastCases
  simp only [Fin.val_last, Nat.lt_irrefl, dite_false]

/-- Splitting a sum over `Fin (n + 1)` at an arbitrary index `p` via `finSkip`. -/
theorem sumFin_finSkip {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Q) :
    sumFin f = f p + sumFin (fun j : Fin n => f (finSkip p j)) := by
  induction n with
  | zero =>
    have hp : p = 0 := Fin.ext (by omega)
    subst hp
    change 0 + f 0 = f 0 + 0
    rw [zero_add, add_zero]
  | succ n ih =>
    refine finLastCases ?_ (fun p' => ?_) p
    · rw [sumFin_succ_last, add_comm]
      congr 1
      apply sumFin_congr
      intro j
      rw [finSkip_last]
    · rw [sumFin_succ_last]
      rw [ih p' (fun i : Fin (n + 1) => f i.castSucc)]
      rw [add_assoc]
      congr 1
      rw [sumFin_succ_last]
      congr 1
      · apply sumFin_congr
        intro j
        rw [finSkip_castSucc_castSucc]
      · rw [finSkip_castSucc_last]

theorem sumFin_single {n : Nat} (k : Fin n) (c : Q) :
    sumFin (fun i : Fin n => if i = k then c else 0) = c := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    rw [sumFin_finSkip k]
    simp only [ite_true]
    have hrest : sumFin (fun j : Fin n => if finSkip k j = k then c else 0) = 0 := by
      have hcongr : sumFin (fun j : Fin n => if finSkip k j = k then c else 0) =
                    sumFin (fun _ : Fin n => (0 : Q)) := by
        apply sumFin_congr
        intro j
        have hne : finSkip k j ≠ k := finSkip_ne k j
        simp [hne]
      rw [hcongr, sumFin_zero]
    rw [hrest, add_zero]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [sumFin_succ_last]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [sumFin_succ_last, sumFin_succ_last]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_pos_of_nonneg_exists_pos {n : Nat} {f : Fin n → Q}
    (hge : ∀ i, 0 ≤ f i) (hpos : ∃ j, 0 < f j) : 0 < sumFin f := by
  rcases hpos with ⟨j, hj⟩
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [sumFin_finSkip j]
    exact add_pos_of_pos_of_nonneg hj (sumFin_nonneg (fun k => hge (finSkip j k)))

theorem eq_zero_of_nonneg_sum_zero {n : Nat} {f : Fin n → Q}
    (hge : ∀ i, 0 ≤ f i) (hsum : sumFin f = 0) : ∀ i, f i = 0 := by
  intro i
  by_cases h0 : f i = 0
  · exact h0
  · have hpos : 0 < f i := lt_of_le_of_ne (hge i) (Ne.symm h0)
    have hlt := sumFin_pos_of_nonneg_exists_pos hge ⟨i, hpos⟩
    rw [hsum] at hlt
    exact False.elim (lt_irrefl 0 hlt)

theorem exists_pos_and_neg_of_sum_zero_ne_zero {n : Nat} {f : Fin n → Q}
    (hsum : sumFin f = 0) (hne : ∃ k, f k ≠ 0) :
    (∃ i, 0 < f i) ∧ (∃ j, f j < 0) := by
  rcases hne with ⟨k, hk⟩
  have hex_pos : ∀ {m : Nat} (g : Fin m → Q), (∃ i, 0 < g i) ∨ (∀ i, g i ≤ 0) := by
    intro m
    induction m with
    | zero => intro _; exact Or.inr (fun i => i.elim0)
    | succ m ih =>
      intro g
      by_cases hlast : 0 < g (Fin.last m)
      · exact Or.inl ⟨Fin.last m, hlast⟩
      · rcases ih (fun i : Fin m => g i.castSucc) with ⟨i, hi⟩ | hall
        · exact Or.inl ⟨i.castSucc, hi⟩
        · right
          intro j
          exact finLastCases (not_lt.mp hlast) (fun j' => hall j') j
  have hex_neg : ∀ {m : Nat} (g : Fin m → Q), (∃ i, g i < 0) ∨ (∀ i, 0 ≤ g i) := by
    intro m
    induction m with
    | zero => intro _; exact Or.inr (fun i => i.elim0)
    | succ m ih =>
      intro g
      by_cases hlast : g (Fin.last m) < 0
      · exact Or.inl ⟨Fin.last m, hlast⟩
      · rcases ih (fun i : Fin m => g i.castSucc) with ⟨i, hi⟩ | hall
        · exact Or.inl ⟨i.castSucc, hi⟩
        · right
          intro j
          exact finLastCases (not_lt.mp hlast) (fun j' => hall j') j
  constructor
  · rcases hex_pos f with h | hall
    · exact h
    · have hge : ∀ i, 0 ≤ -f i := fun i => neg_nonneg.mpr (hall i)
      have hnsum : sumFin (fun i => -f i) = 0 := by rw [sumFin_neg, hsum, neg_zero]
      have hz := eq_zero_of_nonneg_sum_zero hge hnsum k
      have hk0 : f k = 0 := by
        have := congrArg (- ·) hz
        simpa only [neg_neg, neg_zero] using this
      exact False.elim (hk hk0)
  · rcases hex_neg f with h | hall
    · exact h
    · exact False.elim (hk (eq_zero_of_nonneg_sum_zero hall hsum k))

/-- Constructive search for a nonzero element of `f : Fin n → Q`. -/
theorem fin_exists_ne_zero_or_all_zero {n : Nat} (f : Fin n → Q) :
    (∃ i, f i ≠ 0) ∨ (∀ i, f i = 0) := by
  induction n with
  | zero => exact Or.inr (fun i => i.elim0)
  | succ n ih =>
    by_cases hlast : f (Fin.last n) ≠ 0
    · exact Or.inl ⟨Fin.last n, hlast⟩
    · have h0 : f (Fin.last n) = 0 := by
        by_cases he : f (Fin.last n) = 0
        · exact he
        · exact False.elim (hlast he)
      rcases ih (fun i : Fin n => f i.castSucc) with ⟨i, hi⟩ | hall
      · exact Or.inl ⟨i.castSucc, hi⟩
      · right
        intro j
        exact finLastCases h0 hall j

/-- Constructive search for a negative element of `f : Fin n → Q`. -/
theorem fin_exists_neg_or_all_nonneg {n : Nat} (f : Fin n → Q) :
    (∃ i, f i < 0) ∨ (∀ i, 0 ≤ f i) := by
  induction n with
  | zero => exact Or.inr (fun i => i.elim0)
  | succ n ih =>
    by_cases hlast : f (Fin.last n) < 0
    · exact Or.inl ⟨Fin.last n, hlast⟩
    · rcases ih (fun i : Fin n => f i.castSucc) with ⟨i, hi⟩ | hall
      · exact Or.inl ⟨i.castSucc, hi⟩
      · right
        intro j
        exact finLastCases (not_lt.mp hlast) hall j

/-- Constructive choice on finite domains `Fin n` (zero `Classical.choice`). -/
theorem fin_choice {n : Nat} {α : Type} {P : Fin n → α → Prop}
    (h : ∀ i : Fin n, ∃ a : α, P i a) :
    ∃ f : Fin n → α, ∀ i : Fin n, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rcases h (Fin.last n) with ⟨aLast, haLast⟩
    rcases ih (fun i : Fin n => h i.castSucc) with ⟨fInit, hfInit⟩
    refine ⟨finLastCases aLast fInit, ?_⟩
    intro i
    refine finLastCases ?_ ?_ i
    · simpa only [finLastCases_last] using haLast
    · intro j
      simpa only [finLastCases_castSucc] using hfInit j

/-- Split a sum over `Fin (m + n)` into `Fin m` and `Fin n`. -/
theorem sumFin_add_split {m n : Nat} (f : Fin (m + n) → Q) :
    sumFin f = sumFin (fun i : Fin m => f (Fin.castAdd n i)) +
               sumFin (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero =>
    rw [sumFin_zero_dim, add_zero]
    exact sumFin_congr (fun i => rfl)
  | succ n ih =>
    have h1 : sumFin f = sumFin (fun k : Fin (m + n) => f k.castSucc) + f (Fin.last (m + n)) := rfl
    rw [h1, ih (fun k : Fin (m + n) => f k.castSucc), add_assoc]
    rfl

end Q

end ConvexGeom
