-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-!
# 100% Choice-Free Exact Rational Field `Q` (`Init`-only)

Constructive exact rational numbers built directly as a quotient of
`(num : Int, den : Nat, den_pos : 0 < den)` with choice-free, gap-free proofs
and zero external dependencies.
-/

namespace HypercontractivityArrow

instance instAssocIntAdd : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
instance instCommIntAdd : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩
instance instAssocIntMul : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
instance instCommIntMul : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

/-- Raw exact fraction with strictly positive denominator. -/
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
  have t1 : a1.num * b1.num * ((a2.den : Int) * (b2.den : Int)) =
      (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
  have t2 : a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) =
      (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by ac_rfl
  rw [t1, t2, ha, hb]

theorem inv_num_den_rel (a : RawQ) (hnz : a.num ≠ 0) :
    (inv a).num * a.num = (a.den : Int) * ((inv a).den : Int) := by
  unfold inv
  simp only [hnz, ↓reduceDIte]
  split
  · rename_i hpos
    have hnat : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    simp only [hnat]
  · rename_i hnpos
    have hneg : a.num < 0 := by omega
    have hnat : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
    simp only [hnat, Int.neg_mul, Int.mul_neg]

theorem inv_resp {a b : RawQ} (h : equiv a b) : equiv (inv a) (inv b) := by
  unfold equiv at h ⊢
  have had : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hbd : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  rcases Decidable.em (a.num = 0) with ha0 | ha0
  · have hb0 : b.num = 0 := by
      rw [ha0, Int.zero_mul] at h
      cases Int.mul_eq_zero.mp h.symm with
      | inl hb => exact hb
      | inr hd => omega
    unfold inv
    simp only [ha0, hb0, ↓reduceDIte]
  · have hb0 : b.num ≠ 0 := by
      intro hb
      rw [hb, Int.zero_mul] at h
      cases Int.mul_eq_zero.mp h with
      | inl ha => exact ha0 ha
      | inr hd => omega
    have ha_rel := inv_num_den_rel a ha0
    have hb_rel := inv_num_den_rel b hb0
    have hprod_nz : a.num * b.num ≠ 0 := Int.mul_ne_zero ha0 hb0
    apply Int.eq_of_mul_eq_mul_right hprod_nz
    have hL : (inv a).num * ((inv b).den : Int) * (a.num * b.num) =
        (b.num * (a.den : Int)) * (((inv a).den : Int) * ((inv b).den : Int)) := by
      have s1 : (inv a).num * ((inv b).den : Int) * (a.num * b.num) =
          ((inv a).num * a.num) * (((inv b).den : Int) * b.num) := by ac_rfl
      rw [s1, ha_rel]; ac_rfl
    have hR : (inv b).num * ((inv a).den : Int) * (a.num * b.num) =
        (a.num * (b.den : Int)) * (((inv a).den : Int) * ((inv b).den : Int)) := by
      have s1 : (inv b).num * ((inv a).den : Int) * (a.num * b.num) =
          ((inv b).num * b.num) * (((inv a).den : Int) * a.num) := by ac_rfl
      rw [s1, hb_rel]; ac_rfl
    rw [hL, hR, h]

def beq (a b : RawQ) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))
def ble (a b : RawQ) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def blt (a b : RawQ) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

theorem beq_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    beq a1 b1 = beq a2 b2 := by
  unfold beq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => equiv_trans (equiv_symm ha) (equiv_trans h hb),
         fun h => equiv_trans ha (equiv_trans h (equiv_symm hb))⟩

theorem ble_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    ble a1 b1 = ble a2 b2 := by
  unfold ble
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have aux : ∀ {x1 x2 y1 y2 : RawQ}, equiv x1 x2 → equiv y1 y2 →
      x1.num * (y1.den : Int) ≤ y1.num * (x1.den : Int) →
      x2.num * (y2.den : Int) ≤ y2.num * (x2.den : Int) := by
    intro x1 x2 y1 y2 hx hy hle
    have hpos : (0 : Int) < (x1.den : Int) * (y1.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr x1.den_pos) (Int.natCast_pos.mpr y1.den_pos)
    have hpos2 : (0 : Int) < (x2.den : Int) * (y2.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr x2.den_pos) (Int.natCast_pos.mpr y2.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos2)
    have rL : x1.num * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int)) =
        x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      have s1 : x1.num * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int)) =
          (x1.num * (x2.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by ac_rfl
      have s2 : x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) =
          (x2.num * (x1.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by ac_rfl
      rw [s1, s2, hx]
    have rR : y1.num * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int)) =
        y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      have s1 : y1.num * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int)) =
          (y1.num * (y2.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by ac_rfl
      have s2 : y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) =
          (y2.num * (y1.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by ac_rfl
      rw [s1, s2, hy]
    rw [rL, rR] at hm
    exact Int.le_of_mul_le_mul_right hm hpos
  exact ⟨aux ha hb, aux (equiv_symm ha) (equiv_symm hb)⟩

theorem blt_resp {a1 a2 b1 b2 : RawQ} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    blt a1 b1 = blt a2 b2 := by
  have h1 : ∀ x y : RawQ, blt x y = !(ble y x) := by
    intro x y
    unfold blt ble
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    exact Int.not_le.symm
  rw [h1, h1, ble_resp hb ha]

end RawQ

instance instSetoidRawQ : Setoid RawQ where
  r := RawQ.equiv
  iseqv := ⟨RawQ.equiv_refl, RawQ.equiv_symm, RawQ.equiv_trans⟩

/-- 100% choice-free exact rational numbers `Q`. -/
def Q : Type := Quotient instSetoidRawQ

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk instSetoidRawQ ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 Nat.zero_lt_one

instance : OfNat Q n where
  ofNat := ofInt (Int.ofNat n)

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk instSetoidRawQ (RawQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawQ.add_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk instSetoidRawQ (RawQ.neg a))
    (fun _ _ h => Quotient.sound (RawQ.neg_resp h))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk instSetoidRawQ (RawQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawQ.mul_resp ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk instSetoidRawQ (RawQ.inv a))
    (fun _ _ h => Quotient.sound (RawQ.inv_resp h))

def div (a b : Q) : Q := mul a (inv b)

def pow : Q → Nat → Q
  | _, 0 => 1
  | q, n + 1 => mul (pow q n) q

def beq : Q → Q → Bool :=
  Quotient.lift₂ RawQ.beq (fun _ _ _ _ ha hb => RawQ.beq_resp ha hb)

def ble : Q → Q → Bool :=
  Quotient.lift₂ RawQ.ble (fun _ _ _ _ ha hb => RawQ.ble_resp ha hb)

def blt : Q → Q → Bool :=
  Quotient.lift₂ RawQ.blt (fun _ _ _ _ ha hb => RawQ.blt_resp ha hb)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : HPow Q Nat Q := ⟨pow⟩
instance : LE Q := ⟨fun a b => ble a b = true⟩
instance : LT Q := ⟨fun a b => blt a b = true⟩
postfix:max "⁻¹" => Q.inv

theorem beq_eq_true_iff (a b : Q) : beq a b = true ↔ a = b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change RawQ.beq x y = true ↔ Quotient.mk instSetoidRawQ x = Quotient.mk instSetoidRawQ y
  unfold RawQ.beq
  rw [decide_eq_true_eq]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

instance : DecidableEq Q := fun a b =>
  match h : beq a b with
  | true => isTrue ((beq_eq_true_iff a b).mp h)
  | false => isFalse (fun heq => by have := (beq_eq_true_iff a b).mpr heq; rw [h] at this; cases this)

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (ble a b = true))

instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (blt a b = true))

/-! ## Concrete Rational Reduction Lemmas -/

theorem ofNat_eq_mk (n : Nat) : (OfNat.ofNat n : Q) = mk (Int.ofNat n) 1 Nat.zero_lt_one := rfl
theorem mk_add_mk (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 + mk n2 d2 h2 = mk (n1 * d2 + n2 * d1) (d1 * d2) (Nat.mul_pos h1 h2) := rfl
theorem mk_neg (n : Int) (d : Nat) (h : 0 < d) : -(mk n d h) = mk (-n) d h := rfl
theorem mk_sub_mk (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 - mk n2 d2 h2 = mk (n1 * d2 + (-n2) * d1) (d1 * d2) (Nat.mul_pos h1 h2) := rfl
theorem mk_mul_mk (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 * mk n2 d2 h2 = mk (n1 * n2) (d1 * d2) (Nat.mul_pos h1 h2) := rfl
theorem mk_inv_pos (n : Int) (d : Nat) (h : 0 < d) (hn : 0 < n) :
    (mk n d h)⁻¹ = mk (d : Int) n.natAbs (Int.natAbs_pos.mpr (Int.ne_of_gt hn)) := by
  change Quotient.mk instSetoidRawQ (RawQ.inv ⟨n, d, h⟩) = _
  unfold RawQ.inv
  have hnz : n ≠ 0 := Int.ne_of_gt hn
  simp only [hnz, hn, ↓reduceDIte, ↓reduceIte]
  rfl
theorem mk_inv_neg (n : Int) (d : Nat) (h : 0 < d) (hn : n < 0) :
    (mk n d h)⁻¹ = mk (-(d : Int)) n.natAbs (Int.natAbs_pos.mpr (Int.ne_of_lt hn)) := by
  change Quotient.mk instSetoidRawQ (RawQ.inv ⟨n, d, h⟩) = _
  unfold RawQ.inv
  have hnz : n ≠ 0 := Int.ne_of_lt hn
  have hnpos : ¬ (0 < n) := by omega
  simp only [hnz, hnpos, ↓reduceDIte, ↓reduceIte]
  rfl
theorem mk_eq_mk_iff (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 = mk n2 d2 h2 ↔ n1 * d2 = n2 * d1 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem mk_le_mk_iff (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 ≤ mk n2 d2 h2 ↔ n1 * d2 ≤ n2 * d1 := by
  change RawQ.ble ⟨n1, d1, h1⟩ ⟨n2, d2, h2⟩ = true ↔ _
  unfold RawQ.ble
  exact decide_eq_true_iff
theorem mk_lt_mk_iff (n1 n2 : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    mk n1 d1 h1 < mk n2 d2 h2 ↔ n1 * d2 < n2 * d1 := by
  change RawQ.blt ⟨n1, d1, h1⟩ ⟨n2, d2, h2⟩ = true ↔ _
  unfold RawQ.blt
  exact decide_eq_true_iff

theorem pow_zero (q : Q) : q ^ (0 : Nat) = 1 := rfl
theorem pow_succ (q : Q) (n : Nat) : q ^ (n + 1) = q ^ n * q := rfl
theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl
theorem div_def (a b : Q) : a / b = a * b⁻¹ := rfl

/-! ## Field & Ordered Ring Laws (100% Choice-Free) -/

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
  rw [Int.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) *
           ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) *
           (((x.den * y.den) * z.den : Nat) : Int)
  rw [Nat.mul_assoc x.den y.den z.den]
  congr 1
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : x.num * (y.den : Int) * (z.den : Int) = x.num * ((y.den : Int) * (z.den : Int)) := by ac_rfl
  have t2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
  have t3 : z.num * ((x.den : Int) * (y.den : Int)) = z.num * (y.den : Int) * (x.den : Int) := by ac_rfl
  rw [t1, t2, t3, Int.add_assoc]

theorem add_zero (a : Q) : a + 0 = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change (x.num * (1 : Nat) + 0 * x.den) * x.den = x.num * ((x.den * 1 : Nat) : Int)
  simp [Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem zero_add (a : Q) : 0 + a = a := by rw [add_comm, add_zero]

theorem neg_add_cancel (a : Q) : -a + a = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change (-x.num * x.den + x.num * x.den) * (1 : Nat) = 0 * ((x.den * x.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]

theorem add_neg_cancel (a : Q) : a + -a = 0 := by rw [add_comm, neg_add_cancel]

theorem add_right_cancel {a b : Q} (c : Q) (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· + -c) h
  simpa only [add_assoc, add_neg_cancel, add_zero] using h1

theorem add_left_cancel (a : Q) {b c : Q} (h : a + b = a + c) : b = c := by
  rw [add_comm a b, add_comm a c] at h
  exact add_right_cancel a h

theorem neg_zero : -(0 : Q) = 0 := Quotient.sound (show (-(0 : Int)) * (1 : Nat) = 0 * (1 : Nat) by decide)

theorem neg_neg (a : Q) : -(-a) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change -(-x.num) * x.den = x.num * x.den
  rw [Int.neg_neg]

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  apply add_left_cancel (a + b)
  rw [add_neg_cancel, add_comm a b, ← add_assoc, add_assoc b a (-a),
      add_neg_cancel, add_zero, add_neg_cancel]

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a
theorem add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
theorem sub_add_cancel (a b : Q) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
theorem sub_zero (a : Q) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
         (y.num * x.num) * ((x.den * y.den : Nat) : Int)
  rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
  rw [Nat.mul_assoc x.den y.den z.den, Int.mul_assoc x.num y.num z.num]

theorem one_mul (a : Q) : 1 * a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change (1 * x.num) * x.den = x.num * ((1 * x.den : Nat) : Int)
  simp [Int.one_mul, Nat.one_mul]

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change (0 * x.num) * (1 : Nat) = 0 * ((1 * x.den : Nat) : Int)
  simp [Int.zero_mul]

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change (x.num * y.den + y.num * x.den) * z.num * (((x.den * z.den) * (y.den * z.den) : Nat) : Int) =
         ((x.num * z.num) * ((y.den * z.den : Nat) : Int) + (y.num * z.num) * ((x.den * z.den : Nat) : Int)) *
           (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  rw [mul_comm, add_mul, mul_comm, mul_comm c a]

theorem neg_mul (a b : Q) : -a * b = -(a * b) := by
  apply add_right_cancel (a * b)
  rw [← add_mul, neg_add_cancel, zero_mul, neg_add_cancel]

theorem mul_neg (a b : Q) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  have hnz : x.num ≠ 0 := by
    intro h0
    apply hx
    exact Quotient.sound (show x.num * (1 : Nat) = 0 * x.den by simp [h0])
  change (x.num * (RawQ.inv x).num) * (1 : Int) = 1 * ((x.den * (RawQ.inv x).den : Nat) : Int)
  rw [Int.mul_one, Int.one_mul, Int.natCast_mul, Int.mul_comm, RawQ.inv_num_den_rel x hnz]

theorem inv_mul_cancel (a : Q) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem inv_zero : (0 : Q)⁻¹ = 0 := Quotient.sound (show (0 : Int) * (1 : Nat) = 0 * (1 : Nat) by decide)

theorem inv_eq_of_mul_eq_one {a b : Q} (h : a * b = 1) : a⁻¹ = b := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact (by
      have h10 : (0 : Q) ≠ 1 := by
        intro heq
        have := Quotient.exact heq
        exact (by decide : (0 : Int) * (1 : Nat) ≠ (1 : Int) * (1 : Nat)) this
      exact h10 h)
  have h1 := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, inv_mul_cancel a ha, one_mul, mul_one] at h1
  exact h1.symm

theorem mul_inv (a b : Q) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  rcases Decidable.em (a = 0) with ha | ha
  · rw [ha, zero_mul, inv_zero, zero_mul]
  · rcases Decidable.em (b = 0) with hb | hb
    · rw [hb, mul_zero, inv_zero, mul_zero]
    · apply inv_eq_of_mul_eq_one
      have hrw : (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by
        rw [mul_assoc, ← mul_assoc b a⁻¹, mul_comm b a⁻¹, mul_assoc a⁻¹, ← mul_assoc]
      rw [hrw, mul_inv_cancel a ha, mul_inv_cancel b hb, one_mul]

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases Decidable.em (b = 0) with hb | hb
    · exact Or.inr hb
    · left
      have h1 := congrArg (· * b⁻¹) h
      rw [mul_assoc, mul_inv_cancel b hb, mul_one, zero_mul] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : a * b / b = a := by
  rw [div_def, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem add_div (a b c : Q) : (a + b) / c = a / c + b / c := by
  rw [div_def, div_def, div_def, add_mul]

theorem neg_div (a b : Q) : (-a) / b = -(a / b) := by
  rw [div_def, div_def, neg_mul]

theorem zero_div (b : Q) : (0 : Q) / b = 0 := by
  rw [div_def, zero_mul]

/-! ## Order Laws (100% Choice-Free) -/

theorem le_refl {a : Q} : a ≤ a := by
  refine Quotient.inductionOn a fun x => ?_
  change RawQ.ble x x = true
  unfold RawQ.ble; exact decide_eq_true (Int.le_refl _)

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_) h1 h2
  change RawQ.ble x y = true at hxy
  change RawQ.ble y z = true at hyz
  change RawQ.ble x z = true
  unfold RawQ.ble at hxy hyz ⊢
  rw [decide_eq_true_eq] at hxy hyz ⊢
  have hyd : (0 : Int) < y.den := Int.natCast_pos.mpr y.den_pos
  have hxd : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos
  have hzd : (0 : Int) < z.den := Int.natCast_pos.mpr z.den_pos
  have m1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hzd)
  have m2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt hxd)
  have r1 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by ac_rfl
  have r2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
  have r3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
  rw [r1, r2] at m1
  rw [r3] at m2
  exact Int.le_of_mul_le_mul_right (Int.le_trans m1 m2) hyd

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_) h1 h2
  change RawQ.ble x y = true at hxy
  change RawQ.ble y x = true at hyx
  unfold RawQ.ble at hxy hyx
  rw [decide_eq_true_eq] at hxy hyx
  exact Int.le_antisymm hxy hyx

theorem not_le {a b : Q} : ¬(a ≤ b) ↔ b < a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change ¬(RawQ.ble x y = true) ↔ RawQ.blt y x = true
  unfold RawQ.ble RawQ.blt
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact Int.not_le

theorem not_lt {a b : Q} : ¬(a < b) ↔ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change ¬(RawQ.blt x y = true) ↔ RawQ.ble y x = true
  unfold RawQ.ble RawQ.blt
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact Int.not_lt

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) h
  change RawQ.blt x y = true at hxy
  change RawQ.ble x y = true
  unfold RawQ.blt at hxy
  unfold RawQ.ble
  rw [decide_eq_true_eq] at hxy ⊢
  exact Int.le_of_lt hxy

theorem lt_of_le_of_ne {a b : Q} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  apply not_le.mp
  intro hba
  exact h2 (le_antisymm h1 hba)

theorem ne_of_gt {a b : Q} (h : a < b) : b ≠ a := by
  intro heq
  rw [heq] at h
  exact (not_le.mpr h) le_refl

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply not_le.mp
  intro hca
  exact (not_le.mpr h2) (le_trans hca h1)

theorem add_le_add_right {a b c : Q} : a + c ≤ b + c ↔ a ≤ b := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change RawQ.ble (RawQ.add x z) (RawQ.add y z) = true ↔ RawQ.ble x y = true
  unfold RawQ.ble RawQ.add
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [Int.natCast_mul, Int.add_mul]
  have hzd : (0 : Int) < (z.den : Int) * (z.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr z.den_pos)
  have t1 : x.num * (z.den : Int) * ((y.den : Int) * (z.den : Int)) =
      (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
  have t2 : y.num * (z.den : Int) * ((x.den : Int) * (z.den : Int)) =
      (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
  have t3 : z.num * (x.den : Int) * ((y.den : Int) * (z.den : Int)) =
      z.num * (y.den : Int) * ((x.den : Int) * (z.den : Int)) := by ac_rfl
  rw [t1, t2, t3]
  constructor
  · intro h
    have h' : x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) ≤
        y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by omega
    exact Int.le_of_mul_le_mul_right h' hzd
  · intro h
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hzd)
    omega

theorem add_le_add_left {a b c : Q} : c + a ≤ c + b ↔ a ≤ b := by
  rw [add_comm c a, add_comm c b, add_le_add_right]

theorem add_lt_add_right {a b c : Q} : a + c < b + c ↔ a < b := by
  rw [← not_le, ← not_le, add_le_add_right]

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 := add_le_add_right (c := b) |>.mpr ha
  rw [zero_add] at h1
  exact le_trans hb h1

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := (add_le_add_right (c := -a + -b)).mpr h
  have s1 : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have s2 : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rwa [s1, s2] at h1

theorem neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  apply not_le.mp
  intro hle
  have h1 := neg_le_neg hle
  rw [neg_neg, neg_neg] at h1
  exact (not_le.mpr h) h1

theorem lt_iff_sub_pos (a b : Q) : a < b ↔ 0 < b - a := by
  constructor
  · intro h
    have h1 := (add_lt_add_right (c := -a)).mpr h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
  · intro h
    have h1 := (add_lt_add_right (c := a)).mpr h
    rwa [zero_add, sub_add_cancel] at h1

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change RawQ.ble ⟨0, 1, Nat.zero_lt_one⟩ x = true at hx
  change RawQ.ble ⟨0, 1, Nat.zero_lt_one⟩ y = true at hy
  change RawQ.ble ⟨0, 1, Nat.zero_lt_one⟩ (RawQ.mul x y) = true
  unfold RawQ.ble at hx hy ⊢
  unfold RawQ.mul
  rw [decide_eq_true_eq] at hx hy ⊢
  simp only [Int.zero_mul] at hx hy ⊢
  have hx' : 0 ≤ x.num := by omega
  have hy' : 0 ≤ y.num := by omega
  have hm := Int.mul_nonneg hx' hy'
  omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  apply lt_of_le_of_ne (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  intro h0
  cases mul_eq_zero.mp h0.symm with
  | inl ha0 => exact ne_of_gt ha ha0
  | inr hb0 => exact ne_of_gt hb hb0

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := by
    have h1 := (add_le_add_right (c := -a)).mpr h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
  have hmul : 0 ≤ c * (b - a) := mul_nonneg hc hsub
  rw [mul_sub] at hmul
  have h2 := (add_le_add_right (c := c * a)).mpr hmul
  rwa [zero_add, sub_add_cancel] at h2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hsub : 0 < b - a := (lt_iff_sub_pos a b).mp h
  have hmul : 0 < c * (b - a) := mul_pos hc hsub
  rw [mul_sub] at hmul
  exact (lt_iff_sub_pos (c * a) (c * b)).mpr hmul

theorem mul_neg_of_pos_of_neg {a b : Q} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := mul_lt_mul_of_pos_left hb ha
  rwa [mul_zero] at h

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < a⁻¹ := by
  rcases Decidable.em (0 < a⁻¹) with h | h
  · exact h
  · have hle : a⁻¹ ≤ 0 := not_lt.mp h
    have hmul : a * a⁻¹ ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [mul_inv_cancel a (ne_of_gt ha), mul_zero] at hmul
    have h01 : (0 : Q) < 1 := by
      change RawQ.blt ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ = true
      unfold RawQ.blt; decide
    exact False.elim ((not_le.mpr h01) hmul)

theorem pow_pos {a : Q} {n : Nat} (ha : 0 < a) : 0 < a ^ n := by
  induction n with
  | zero =>
    change RawQ.blt ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ = true
    unfold RawQ.blt; decide
  | succ k ih => rw [pow_succ]; exact mul_pos ih ha

theorem pow_nonneg {a : Q} {n : Nat} (ha : 0 ≤ a) : 0 ≤ a ^ n := by
  induction n with
  | zero =>
    change RawQ.ble ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ = true
    unfold RawQ.ble; decide
  | succ k ih => rw [pow_succ]; exact mul_nonneg ih ha

end Q

instance instAssocQAdd : Std.Associative (α := Q) (· + ·) := ⟨Q.add_assoc⟩
instance instCommQAdd : Std.Commutative (α := Q) (· + ·) := ⟨Q.add_comm⟩
instance instAssocQMul : Std.Associative (α := Q) (· * ·) := ⟨Q.mul_assoc⟩
instance instCommQMul : Std.Commutative (α := Q) (· * ·) := ⟨Q.mul_comm⟩

/-- Purely constructive, choice-free decision tactic for concrete `Q` equalities,
    disequalities, and order comparisons. -/
macro "rat_decide" : tactic =>
  `(tactic| (
    simp only [Q.div_def, Q.sub_eq_add_neg, Q.pow_succ, Q.pow_zero, Q.ofNat_eq_mk,
      Q.mk_add_mk, Q.mk_neg, Q.mk_mul_mk, Q.mk_inv_pos, Q.mk_inv_neg,
      Q.mk_eq_mk_iff, Q.mk_le_mk_iff, Q.mk_lt_mk_iff, ne_eq,
      show ∀ (n : Nat), (OfNat.ofNat n : Q) = Q.mk (Int.ofNat n) 1 Nat.zero_lt_one from fun _ => rfl]
    try decide))

/-! ## Shared Algebraic and Order Helpers over `Q` -/

theorem rat_mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := Q.mul_sub a b c
theorem rat_sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := Q.sub_mul a b c
theorem rat_add_div (a b c : Q) : (a + b) / c = a / c + b / c := Q.add_div a b c
theorem rat_neg_div (a b : Q) : (-a) / b = -(a / b) := Q.neg_div a b
theorem rat_zero_div (b : Q) : (0 : Q) / b = 0 := Q.zero_div b
theorem rat_sub_zero (a : Q) : a - 0 = a := Q.sub_zero a
theorem rat_mul_inv (a b : Q) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := Q.mul_inv a b
theorem rat_lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := Q.lt_of_le_of_lt h1 h2

theorem rat_neg_pos_of_neg {a : Q} (h : a < 0) : 0 < -a := by
  have := Q.neg_lt_neg h
  rwa [Q.neg_zero] at this

theorem rat_sq_nonneg (a : Q) : 0 ≤ a * a := by
  rcases Decidable.em (0 ≤ a) with h | h
  · exact Q.mul_nonneg h h
  · have hlt : a < 0 := Q.not_le.mp h
    have hneg : 0 ≤ -a := Q.le_of_lt (rat_neg_pos_of_neg hlt)
    have hmul : 0 ≤ (-a) * (-a) := Q.mul_nonneg hneg hneg
    rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at hmul

theorem rat_sq_eq_zero_iff (a : Q) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases Q.mul_eq_zero.mp h with
    | inl ha => exact ha
    | inr ha => exact ha
  · intro h
    rw [h, Q.mul_zero]

theorem rat_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Q.add_nonneg ha hb

theorem rat_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h3 : a + c ≤ b + c := (Q.add_le_add_right (c := c)).mpr h1
  have h4 : b + c ≤ b + d := (Q.add_le_add_left (c := b)).mpr h2
  exact Q.le_trans h3 h4

theorem rat_mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Q.mul_le_mul_of_nonneg_left h hc

theorem rat_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Q.mul_le_mul_of_nonneg_right h hc

theorem rat_mul_le_mul {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  Q.le_trans (Q.mul_le_mul_of_nonneg_right hab hc)
             (Q.mul_le_mul_of_nonneg_left hcd hb)

theorem rat_le_of_sq_le_sq {x y : Q} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x * x ≤ y * y) :
    x ≤ y := by
  rcases Decidable.em (x ≤ y) with h | h
  · exact h
  · have hlt : y < x := Q.not_le.mp h
    have hdiff : 0 < x - y := (Q.lt_iff_sub_pos y x).mp hlt
    have hsum : 0 < x + y := by
      have hx0 : 0 < x := Q.lt_of_le_of_lt hy hlt
      have h1 := (Q.add_lt_add_right (c := y)).mpr hx0
      rw [Q.zero_add] at h1
      exact Q.lt_of_le_of_lt hy h1
    have hprod : 0 < (x - y) * (x + y) := Q.mul_pos hdiff hsum
    have hid : (x - y) * (x + y) = x * x - y * y := by
      rw [Q.sub_mul, Q.mul_add, Q.mul_add, Q.mul_comm y x]
      rw [Q.sub_eq_add_neg, Q.neg_add, ← Q.add_assoc, Q.add_assoc (x * x),
          Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
    rw [hid] at hprod
    have hlt2 : y * y < x * x := (Q.lt_iff_sub_pos (y * y) (x * x)).mpr hprod
    exact False.elim ((Q.not_le.mpr hlt2) hsq)

theorem rat_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Q.div_def]
  exact Q.mul_nonneg ha (Q.le_of_lt (Q.inv_pos hb))

theorem rat_div_le_div_of_pos {a b c : Q} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Q.div_def, Q.div_def]
  exact Q.mul_le_mul_of_nonneg_right hab (Q.le_of_lt (Q.inv_pos hc))

theorem rat_half_add_half (a : Q) : a / 2 + a / 2 = a := by
  rw [Q.div_def, ← Q.mul_add]
  have h2 : ((2 : Q)⁻¹ + (2 : Q)⁻¹) = 1 := by rat_decide
  rw [h2, Q.mul_one]

theorem rat_div_two_eq_mul_half (a : Q) : a / 2 = (1 / 2 : Q) * a := by
  rw [Q.div_def, Q.div_def, Q.one_mul, Q.mul_comm]

theorem rat_add_eq_zero_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have h1 := (Q.add_le_add_left (c := a)).mpr hb
    rw [Q.add_zero, hab] at h1
    exact h1
  have ha_eq : a = 0 := Q.le_antisymm ha0 ha
  rw [ha_eq, Q.zero_add] at hab
  exact ⟨ha_eq, hab⟩

theorem rat_half_add_sq_eq (u v : Q) :
    ((u + v) * (u + v) + (u - v) * (u - v)) / 2 = u * u + v * v := by
  have h1 : (u + v) * (u + v) = u * u + u * v + v * u + v * v := by
    rw [Q.add_mul, Q.mul_add, Q.mul_add, ← Q.add_assoc]
  have h2 : (u - v) * (u - v) = u * u - u * v - v * u + v * v := by
    rw [Q.sub_mul, Q.mul_sub, Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, ← Q.add_assoc]
  rw [h1, h2]
  have h3 : (u * u + u * v + v * u + v * v) + (u * u - u * v - v * u + v * v)
      = (u * u + v * v) + (u * u + v * v) := by
    rw [Q.mul_comm v u, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    have hrw : (u * u + u * v + u * v + v * v) + (u * u + -(u * v) + -(u * v) + v * v) =
        ((u * u + v * v) + (u * u + v * v)) + ((u * v + -(u * v)) + (u * v + -(u * v))) := by ac_rfl
    rw [hrw, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
  rw [h3, Q.add_div, rat_half_add_half]

theorem rat_half_mul_pair_eq (a b c d : Q) :
    (a * c + b * d) / 2 = ((a + b) / 2) * ((c + d) / 2) + ((a - b) / 2) * ((c - d) / 2) := by
  have hnum : (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.sub_mul, Q.mul_sub, Q.mul_sub]
    have h2x : ∀ x : Q, x + x = 2 * x := by
      intro x
      have h11 : (1 : Q) + 1 = 2 := by rat_decide
      rw [← h11, Q.add_mul, Q.one_mul]
    rw [Q.mul_add, ← h2x (a * c), ← h2x (b * d)]
    rw [Q.sub_eq_add_neg (a * c), Q.sub_eq_add_neg (b * c), Q.sub_eq_add_neg,
        Q.neg_add, Q.neg_neg]
    have hrw :
        (a * c + a * d + (b * c + b * d)) + (a * c + -(a * d) + (-(b * c) + b * d)) =
        (a * c + a * c) + (b * d + b * d) + ((a * d + -(a * d)) + (b * c + -(b * c))) := by ac_rfl
    rw [hrw, Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
  have hdiv : ((a + b) / 2) * ((c + d) / 2) + ((a - b) / 2) * ((c - d) / 2)
      = ((a + b) * (c + d) + (a - b) * (c - d)) / 4 := by
    rw [Q.div_def, Q.div_def, Q.div_def, Q.div_def, Q.div_def]
    have hinv : (2 : Q)⁻¹ * (2 : Q)⁻¹ = (4 : Q)⁻¹ := by rat_decide
    have assoc1 : ∀ x y : Q, (x * (2 : Q)⁻¹) * (y * (2 : Q)⁻¹) = (x * y) * (4 : Q)⁻¹ := by
      intro x y
      have hrw : (x * (2 : Q)⁻¹) * (y * (2 : Q)⁻¹) = (x * y) * ((2 : Q)⁻¹ * (2 : Q)⁻¹) := by ac_rfl
      rw [hrw, hinv]
    rw [assoc1, assoc1, ← Q.add_mul]
  rw [hdiv, hnum]
  have h24 : (2 : Q) * (a * c + b * d) / 4 = (a * c + b * d) / 2 := by
    rw [Q.div_def, Q.div_def, Q.mul_comm (2 : Q), Q.mul_assoc]
    have hq : (2 : Q) * (4 : Q)⁻¹ = (2 : Q)⁻¹ := by rat_decide
    rw [hq]
  exact h24.symm

theorem rat_fourth_moment_pair (u v : Q) :
    (((u + v) * (u + v)) * ((u + v) * (u + v)) +
     ((u - v) * (u - v)) * ((u - v) * (u - v))) / 2
    = (u * u) * (u * u) + 6 * ((u * u) * (v * v)) + (v * v) * (v * v) := by
  let a := u * u + v * v
  let b := 2 * (u * v)
  have hp : (u + v) * (u + v) = a + b := by
    change (u + v) * (u + v) = (u * u + v * v) + 2 * (u * v)
    have h11 : (1 : Q) + 1 = 2 := by rat_decide
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm v u, ← h11, Q.add_mul, Q.one_mul]
    ac_rfl
  have hm : (u - v) * (u - v) = a - b := by
    change (u - v) * (u - v) = (u * u + v * v) - 2 * (u * v)
    have h11 : (1 : Q) + 1 = 2 := by rat_decide
    rw [Q.sub_mul, Q.mul_sub, Q.mul_sub, Q.mul_comm v u, ← h11, Q.add_mul, Q.one_mul]
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.neg_add, Q.neg_neg, Q.neg_add]
    ac_rfl
  rw [hp, hm, rat_half_add_sq_eq]
  change (u * u + v * v) * (u * u + v * v) + (2 * (u * v)) * (2 * (u * v)) = _
  have hsq1 : (u * u + v * v) * (u * u + v * v)
      = (u * u) * (u * u) + 2 * ((u * u) * (v * v)) + (v * v) * (v * v) := by
    have h11 : (1 : Q) + 1 = 2 := by rat_decide
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm (v * v) (u * u),
        ← h11, Q.add_mul, Q.one_mul]
    ac_rfl
  have hsq2 : (2 * (u * v)) * (2 * (u * v)) = 4 * ((u * u) * (v * v)) := by
    have h22 : (2 : Q) * 2 = 4 := by rat_decide
    have h1 : (2 * (u * v)) * (2 * (u * v)) = (2 * 2) * ((u * u) * (v * v)) := by ac_rfl
    rw [h1, h22]
  rw [hsq1, hsq2]
  have h246 : (2 : Q) + 4 = 6 := by rat_decide
  have hrearr : ((u * u) * (u * u) + 2 * ((u * u) * (v * v)) + (v * v) * (v * v)) +
      4 * ((u * u) * (v * v)) =
      (u * u) * (u * u) + (2 * ((u * u) * (v * v)) + 4 * ((u * u) * (v * v))) +
      (v * v) * (v * v) := by ac_rfl
  rw [hrearr, ← Q.add_mul, h246]

end HypercontractivityArrow
