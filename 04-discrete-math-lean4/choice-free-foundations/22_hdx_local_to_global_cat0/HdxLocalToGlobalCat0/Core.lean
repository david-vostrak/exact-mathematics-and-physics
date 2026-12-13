/-
SPDX-License-Identifier: Apache-2.0

Self-contained zero-axiom constructive pure-mathematics core:
- Pure structural Nat arithmetic (zero propext, zero Quot.sound, zero Classical.choice)
- Exact signed integer ring Z = Nat × Nat with definitional/propositional ring identities
- Finite sums sumNat, sumZ
- Constructive ordered field QRat (plain structure, zero quotients)

Every theorem in this module depends on ZERO axioms (`does not depend on any axioms`).
-/

namespace HdxLocalToGlobalCat0.Core

/-! ## 1. Pure Zero-Axiom Natural Number Arithmetic -/

theorem n_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem n_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

theorem n_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (n_zero_add a).symm
  | succ b ih => exact (congrArg Nat.succ ih).trans (n_succ_add b a).symm

theorem n_add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

theorem n_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [n_add_assoc, n_add_comm b c, ← n_add_assoc]

theorem n_add_add_add_comm (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [n_add_assoc a b (c + d), ← n_add_assoc b c d, n_add_comm b c, n_add_assoc c b d, ← n_add_assoc a c (b + d)]

theorem n_zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem n_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem n_mul_one (n : Nat) : n * 1 = n := n_zero_add n

theorem n_one_mul (n : Nat) : 1 * n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem n_succ_mul (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change Nat.succ a * b + Nat.succ a = (a * b + a) + Nat.succ b
    rw [ih]
    change Nat.succ ((a * b + b) + a) = Nat.succ ((a * b + a) + b)
    exact congrArg Nat.succ (n_add_right_comm (a * b) b a)

theorem n_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => exact (n_zero_mul a).symm
  | succ b ih =>
    change a * b + a = Nat.succ b * a
    rw [ih, n_succ_mul]

theorem n_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a * (b + c) + a = a * b + (a * c + a)
    rw [ih, n_add_assoc]

theorem n_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [n_mul_comm, n_mul_add, n_mul_comm c a, n_mul_comm c b]

theorem n_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a * b) * c + a * b = a * (b * c + b)
    rw [ih, n_mul_add]

theorem n_mul_right_comm (a b c : Nat) : a * b * c = a * c * b := by
  rw [n_mul_assoc, n_mul_comm b c, ← n_mul_assoc]

theorem n_mul4_swap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [n_mul_assoc a b (c * d), ← n_mul_assoc b c d, n_mul_comm b c, n_mul_assoc c b d, ← n_mul_assoc a c (b * d)]

theorem n_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem n_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [n_add_comm c a, n_add_comm c b] at h
  exact n_add_right_cancel h

theorem n_le_refl (a : Nat) : a ≤ a := Nat.le.refl

theorem n_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

theorem n_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

theorem n_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ c ih => exact Nat.succ_le_succ ih

theorem n_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [n_add_comm c a, n_add_comm c b]
  exact n_add_le_add_right h c

theorem n_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  n_le_trans (n_add_le_add_right h1 c) (n_add_le_add_left h2 b)

theorem n_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem n_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [n_add_comm c a, n_add_comm c b] at h
  exact n_le_of_add_le_add_right h

theorem n_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero => rw [n_zero_mul, n_zero_mul]; exact n_le_refl 0
  | succ c ih =>
    rw [n_succ_mul, n_succ_mul]
    exact n_add_le_add ih h

theorem n_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [n_mul_comm a c, n_mul_comm b c]
  exact n_mul_le_mul_left c h

theorem n_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero 0 hb)
    | succ b =>
      change 0 < Nat.succ a * b + Nat.succ a
      exact Nat.succ_le_succ (Nat.zero_le _)

theorem n_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  change Nat.succ (a + c) ≤ b + c
  rw [← n_succ_add]
  exact n_add_le_add_right h c

theorem n_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rw [n_add_comm c a, n_add_comm c b]
  exact n_add_lt_add_right h c

theorem n_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  change Nat.succ a ≤ b
  apply n_le_of_add_le_add_right (c := c)
  rw [n_succ_add]
  exact h

theorem n_lt_of_add_lt_add_left {a b c : Nat} (h : c + a < c + b) : a < b := by
  rw [n_add_comm c a, n_add_comm c b] at h
  exact n_lt_of_add_lt_add_right h

theorem n_mul_lt_mul_of_pos_left {k a b : Nat} (h : a < b) (hk : 0 < k) : k * a < k * b := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk)
  | succ k =>
    rw [n_succ_mul, n_succ_mul]
    exact Nat.lt_of_le_of_lt (n_add_le_add_right (n_mul_le_mul_left k (Nat.le_of_lt h)) a)
      (n_add_lt_add_left h (k * b))

theorem n_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => exact Or.inl (Nat.zero_le b)
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ b =>
      cases ih b with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem n_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
  cases n_le_total (Nat.succ a) b with
  | inl h => exact Or.inl h
  | inr h =>
    cases n_le_total b a with
    | inl hba => exact Or.inr hba
    | inr hab =>
      cases Nat.eq_or_lt_of_le hab with
      | inl heq => exact Or.inr (heq ▸ n_le_refl a)
      | inr hlt => exact Or.inl hlt

theorem n_le_of_mul_pos_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases n_lt_or_ge b a with
  | inr hab => exact hab
  | inl hba =>
    have hgt : k * b < k * a := n_mul_lt_mul_of_pos_left hba hk
    exact False.elim (Nat.not_le_of_gt hgt h)

theorem n_le_of_mul_pos_right {k a b : Nat} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b := by
  rw [n_mul_comm a k, n_mul_comm b k] at h
  exact n_le_of_mul_pos_left hk h

theorem n_eq_of_mul_pos_left {k a b : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b :=
  n_le_antisymm
    (n_le_of_mul_pos_left hk (h ▸ n_le_refl _))
    (n_le_of_mul_pos_left hk (h.symm ▸ n_le_refl _))

theorem n_eq_of_mul_pos_right {k a b : Nat} (hk : 0 < k) (h : a * k = b * k) : a = b :=
  n_le_antisymm
    (n_le_of_mul_pos_right hk (h ▸ n_le_refl _))
    (n_le_of_mul_pos_right hk (h.symm ▸ n_le_refl _))

theorem n_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d : Nat, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step m _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨Nat.succ d, congrArg Nat.succ hd⟩

theorem n_succ_sub_succ (a b : Nat) : Nat.succ a - Nat.succ b = a - b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.pred ih

theorem n_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => exact (n_succ_sub_succ (a + b) b).trans ih

theorem n_dvd_refl (a : Nat) : a ∣ a := ⟨1, (n_mul_one a).symm⟩

theorem n_dvd_trans {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 * k2, by rw [hk2, hk1, n_mul_assoc]⟩

theorem n_dvd_mul_left (a b : Nat) : a ∣ b * a := ⟨b, n_mul_comm b a⟩

theorem n_dvd_mul_right (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩

theorem n_dvd_mul_right_of_dvd {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ b * c :=
  n_dvd_trans h (n_dvd_mul_right b c)

theorem n_dvd_mul_left_of_dvd {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ c * b :=
  n_dvd_trans h (n_dvd_mul_left b c)

theorem z_ite_pos {p : Prop} [inst : Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  unfold ite
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem z_ite_neg {p : Prop} [inst : Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  unfold ite
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-! ## 2. Exact Zero-Axiom Signed Integer Ring `Z = Nat × Nat` -/

/-- Exact signed integer represented as formal difference `p - n` (no quotients, zero axioms). -/
structure Z where
  p : Nat
  n : Nat

def zOfNat (k : Nat) : Z := ⟨k, 0⟩
def zZero : Z := ⟨0, 0⟩
def zOne : Z := ⟨1, 0⟩
def zTwo : Z := ⟨2, 0⟩
def zNeg (a : Z) : Z := ⟨a.n, a.p⟩
def zAdd (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def zSub (a b : Z) : Z := zAdd a (zNeg b)
def zMul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def zSq (a : Z) : Z := zMul a a

def zEq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def zLe (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def zLt (a b : Z) : Prop := a.p + b.n < b.p + a.n

instance : Add Z := ⟨zAdd⟩
instance : Sub Z := ⟨zSub⟩
instance : Mul Z := ⟨zMul⟩
instance : Neg Z := ⟨zNeg⟩

/-! Exact `=` ring identities (zero quotients, usable directly with `rw`!). -/

theorem zAdd_comm (a b : Z) : a + b = b + a := by
  cases a with
  | mk ap an =>
    cases b with
    | mk bp bn =>
      change Z.mk (ap + bp) (an + bn) = Z.mk (bp + ap) (bn + an)
      rw [n_add_comm ap bp, n_add_comm an bn]

theorem zAdd_assoc (a b c : Z) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  change Z.mk (_ + _ + _) (_ + _ + _) = Z.mk (_ + (_ + _)) (_ + (_ + _))
  rw [n_add_assoc, n_add_assoc]

theorem zAdd_zero (a : Z) : a + zZero = a := by
  cases a; rfl

theorem zZero_add (a : Z) : zZero + a = a := by
  rw [zAdd_comm, zAdd_zero]

theorem zNeg_neg (a : Z) : -(-a) = a := by
  cases a; rfl

theorem zNeg_zero : -zZero = zZero := rfl

theorem zNeg_add (a b : Z) : -(a + b) = -a + -b := by
  cases a; cases b; rfl

theorem zSub_eq_add_neg (a b : Z) : a - b = a + -b := rfl

theorem zMul_comm (a b : Z) : a * b = b * a := by
  cases a with
  | mk ap an =>
    cases b with
    | mk bp bn =>
      change Z.mk (ap * bp + an * bn) (ap * bn + an * bp) =
             Z.mk (bp * ap + bn * an) (bp * an + bn * ap)
      rw [n_mul_comm ap bp, n_mul_comm an bn, n_mul_comm ap bn, n_mul_comm an bp, n_add_comm (bn * ap)]

theorem zMul_zero (a : Z) : a * zZero = zZero := by
  cases a; rfl

theorem zZero_mul (a : Z) : zZero * a = zZero := by
  rw [zMul_comm, zMul_zero]

theorem zMul_one (a : Z) : a * zOne = a := by
  cases a with
  | mk ap an =>
    change Z.mk (ap * 1 + an * 0) (ap * 0 + an * 1) = Z.mk ap an
    rw [n_mul_one, n_mul_zero, n_mul_zero, n_mul_one, n_zero_add]
    rfl

theorem zOne_mul (a : Z) : zOne * a = a := by
  rw [zMul_comm, zMul_one]

theorem zMul_neg (a b : Z) : a * (-b) = -(a * b) := by
  cases a with
  | mk ap an =>
    cases b with
    | mk bp bn =>
      change Z.mk (ap * bn + an * bp) (ap * bp + an * bn) =
             Z.mk (ap * bn + an * bp) (ap * bp + an * bn)
      rfl

theorem zNeg_mul (a b : Z) : (-a) * b = -(a * b) := by
  rw [zMul_comm, zMul_neg, zMul_comm]

theorem zNeg_mul_neg (a b : Z) : (-a) * (-b) = a * b := by
  rw [zNeg_mul, zMul_neg, zNeg_neg]

theorem zMul_add (a b c : Z) : a * (b + c) = a * b + a * c := by
  cases a with
  | mk ap an =>
    cases b with
    | mk bp bn =>
      cases c with
      | mk cp cn =>
        change Z.mk (ap * (bp + cp) + an * (bn + cn)) (ap * (bn + cn) + an * (bp + cp)) =
               Z.mk ((ap * bp + an * bn) + (ap * cp + an * cn)) ((ap * bn + an * bp) + (ap * cn + an * cp))
        rw [n_mul_add, n_mul_add, n_mul_add, n_mul_add,
            n_add_add_add_comm (ap * bp) (ap * cp) (an * bn) (an * cn),
            n_add_add_add_comm (ap * bn) (ap * cn) (an * bp) (an * cp)]

theorem zAdd_mul (a b c : Z) : (a + b) * c = a * c + b * c := by
  rw [zMul_comm, zMul_add, zMul_comm c a, zMul_comm c b]

theorem zMul_sub (a b c : Z) : a * (b - c) = a * b - a * c := by
  rw [zSub_eq_add_neg, zMul_add, zMul_neg, ← zSub_eq_add_neg]

theorem zSub_mul (a b c : Z) : (a - b) * c = a * c - b * c := by
  rw [zSub_eq_add_neg, zAdd_mul, zNeg_mul, ← zSub_eq_add_neg]

theorem zMul_assoc (a b c : Z) : a * b * c = a * (b * c) := by
  cases a with
  | mk ap an =>
    cases b with
    | mk bp bn =>
      cases c with
      | mk cp cn =>
        change Z.mk ((ap * bp + an * bn) * cp + (ap * bn + an * bp) * cn)
                    ((ap * bp + an * bn) * cn + (ap * bn + an * bp) * cp) =
               Z.mk (ap * (bp * cp + bn * cn) + an * (bp * cn + bn * cp))
                    (ap * (bp * cn + bn * cp) + an * (bp * cp + bn * cn))
        have h1 : (ap * bp + an * bn) * cp + (ap * bn + an * bp) * cn =
                  ap * (bp * cp + bn * cn) + an * (bp * cn + bn * cp) := by
          rw [n_add_mul, n_add_mul, n_mul_add, n_mul_add,
              n_mul_assoc, n_mul_assoc, n_mul_assoc, n_mul_assoc]
          rw [n_add_add_add_comm, n_add_comm (an * (bn * cp)) (an * (bp * cn))]
        have h2 : (ap * bp + an * bn) * cn + (ap * bn + an * bp) * cp =
                  ap * (bp * cn + bn * cp) + an * (bp * cp + bn * cn) := by
          rw [n_add_mul, n_add_mul, n_mul_add, n_mul_add,
              n_mul_assoc, n_mul_assoc, n_mul_assoc, n_mul_assoc]
          rw [n_add_add_add_comm, n_add_comm (an * (bn * cn)) (an * (bp * cp))]
        rw [h1, h2]

theorem zMul4_swap (a b c d : Z) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [zMul_assoc a b (c * d), ← zMul_assoc b c d, zMul_comm b c, zMul_assoc c b d, ← zMul_assoc a c (b * d)]

theorem zOfNat_add (a b : Nat) : zOfNat (a + b) = zOfNat a + zOfNat b := rfl

theorem zOfNat_mul (a b : Nat) : zOfNat (a * b) = zOfNat a * zOfNat b := by
  change Z.mk (a * b) 0 = Z.mk (a * b + 0 * 0) (a * 0 + 0 * b)
  rw [n_mul_zero, n_mul_zero, n_zero_mul]
  rfl

/-! Equivalence `zEq` and Order `zLe`, `zLt` (pure zero-axiom Nat reasoning). -/

theorem zEq_refl (a : Z) : zEq a a := rfl

theorem zEq_symm {a b : Z} (h : zEq a b) : zEq b a := h.symm

theorem zEq_of_eq {a b : Z} (h : a = b) : zEq a b := h ▸ rfl

private theorem n_trans_auxL (ap bp bn cn : Nat) :
    (ap + cn) + (bp + bn) = (ap + bn) + (bp + cn) := by
  rw [n_add_add_add_comm ap cn bp bn, n_add_comm cn bn, n_add_add_add_comm ap bp bn cn]

private theorem n_trans_auxR (an bp bn cp : Nat) :
    (cp + an) + (bp + bn) = (bp + an) + (cp + bn) := by
  rw [n_add_add_add_comm cp an bp bn, n_add_comm cp bp, n_add_add_add_comm bp cp an bn]

theorem zEq_trans {a b c : Z} (h1 : zEq a b) (h2 : zEq b c) : zEq a c := by
  unfold zEq at h1 h2 ⊢
  apply n_add_right_cancel (c := b.p + b.n)
  rw [n_trans_auxL a.p b.p b.n c.n, n_trans_auxR a.n b.p b.n c.p, h1, h2]

theorem zEq_add_congr {a b c d : Z} (h1 : zEq a b) (h2 : zEq c d) : zEq (a + c) (b + d) := by
  unfold zEq at h1 h2 ⊢
  change (a.p + c.p) + (b.n + d.n) = (b.p + d.p) + (a.n + c.n)
  rw [n_add_add_add_comm a.p c.p b.n d.n, n_add_add_add_comm b.p d.p a.n c.n, h1, h2]

theorem zEq_neg_congr {a b : Z} (h : zEq a b) : zEq (-a) (-b) := by
  unfold zEq at h ⊢
  change a.n + b.p = b.n + a.p
  rw [n_add_comm a.n b.p, n_add_comm b.n a.p, h.symm]

theorem zEq_sub_congr {a b c d : Z} (h1 : zEq a b) (h2 : zEq c d) : zEq (a - c) (b - d) :=
  zEq_add_congr h1 (zEq_neg_congr h2)

theorem zEq_mul_left_congr (c : Z) {a b : Z} (h : zEq a b) : zEq (c * a) (c * b) := by
  unfold zEq at h ⊢
  change (c.p * a.p + c.n * a.n) + (c.p * b.n + c.n * b.p) =
         (c.p * b.p + c.n * b.n) + (c.p * a.n + c.n * a.p)
  rw [n_add_add_add_comm (c.p * a.p) (c.n * a.n) (c.p * b.n) (c.n * b.p),
      n_add_add_add_comm (c.p * b.p) (c.n * b.n) (c.p * a.n) (c.n * a.p),
      ← n_mul_add, ← n_mul_add, ← n_mul_add, ← n_mul_add,
      h, n_add_comm a.n b.p, n_add_comm b.n a.p, h]

theorem zEq_mul_right_congr {a b : Z} (h : zEq a b) (c : Z) : zEq (a * c) (b * c) := by
  rw [zMul_comm a c, zMul_comm b c]
  exact zEq_mul_left_congr c h

theorem zEq_mul_congr {a b c d : Z} (h1 : zEq a b) (h2 : zEq c d) : zEq (a * c) (b * d) :=
  zEq_trans (zEq_mul_right_congr h1 c) (zEq_mul_left_congr b h2)

theorem zAdd_neg_self_eq_zero (a : Z) : zEq (a + -a) zZero := by
  unfold zEq zZero
  change (a.p + a.n) + 0 = 0 + (a.n + a.p)
  rw [n_zero_add, n_add_comm a.p a.n]
  rfl

theorem zSub_self_eq_zero (a : Z) : zEq (a - a) zZero := zAdd_neg_self_eq_zero a

theorem zLe_refl (a : Z) : zLe a a := n_le_refl _

theorem zLe_of_eq {a b : Z} (h : a = b) : zLe a b := h ▸ n_le_refl _

theorem zLe_of_zEq {a b : Z} (h : zEq a b) : zLe a b := by
  unfold zEq at h; unfold zLe; rw [h]; exact n_le_refl _

theorem zEq_antisymm {a b : Z} (h1 : zLe a b) (h2 : zLe b a) : zEq a b :=
  n_le_antisymm h1 h2

theorem zLe_trans {a b c : Z} (h1 : zLe a b) (h2 : zLe b c) : zLe a c := by
  unfold zLe at h1 h2 ⊢
  apply n_le_of_add_le_add_right (c := b.p + b.n)
  rw [n_trans_auxL a.p b.p b.n c.n, n_trans_auxR a.n b.p b.n c.p]
  exact n_add_le_add h1 h2

theorem zLe_of_zEq_left {a b c : Z} (h1 : zEq a b) (h2 : zLe b c) : zLe a c :=
  zLe_trans (zLe_of_zEq h1) h2

theorem zLe_of_zEq_right {a b c : Z} (h1 : zLe a b) (h2 : zEq b c) : zLe a c :=
  zLe_trans h1 (zLe_of_zEq h2)

theorem zLe_add {a b c d : Z} (h1 : zLe a b) (h2 : zLe c d) : zLe (a + c) (b + d) := by
  unfold zLe at h1 h2 ⊢
  change (a.p + c.p) + (b.n + d.n) ≤ (b.p + d.p) + (a.n + c.n)
  rw [n_add_add_add_comm a.p c.p b.n d.n, n_add_add_add_comm b.p d.p a.n c.n]
  exact n_add_le_add h1 h2

theorem zLe_neg {a b : Z} (h : zLe a b) : zLe (-b) (-a) := by
  unfold zLe at h ⊢
  change b.n + a.p ≤ a.n + b.p
  rw [n_add_comm b.n a.p, n_add_comm a.n b.p]
  exact h

theorem zLe_of_add_le_add_left {c a b : Z} (h : zLe (c + a) (c + b)) : zLe a b := by
  unfold zLe at h ⊢
  change (c.p + a.p) + (c.n + b.n) ≤ (c.p + b.p) + (c.n + a.n) at h
  rw [n_add_add_add_comm c.p a.p c.n b.n, n_add_add_add_comm c.p b.p c.n a.n] at h
  exact n_le_of_add_le_add_left h

theorem zLe_of_add_le_add_right {a b c : Z} (h : zLe (a + c) (b + c)) : zLe a b := by
  rw [zAdd_comm a c, zAdd_comm b c] at h
  exact zLe_of_add_le_add_left h

theorem zLe_sub_iff_add {a b c : Z} : zLe (a - b) c → zLe a (c + b) := by
  intro h
  have h1 := zLe_add h (zLe_refl b)
  have h2 : zEq a ((a - b) + b) := by
    unfold zEq; change a.p + (a.n + b.p + b.n) = (a.p + b.n + b.p) + a.n
    rw [n_add_assoc a.p b.n b.p, n_add_comm b.n b.p, ← n_add_assoc a.p b.p b.n]
    rw [n_add_assoc a.n b.p b.n, n_add_comm a.n (b.p + b.n),
        ← n_add_assoc a.p (b.p + b.n) a.n, ← n_add_assoc a.p b.p b.n]
  exact zLe_of_zEq_left h2 h1

theorem zSub_nonneg_of_le {a b : Z} (h : zLe a b) : zLe zZero (b - a) := by
  unfold zLe at h ⊢
  change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
  rw [n_zero_add, n_add_comm b.n a.p]
  exact h

theorem zLe_of_sub_nonneg {a b : Z} (h : zLe zZero (b - a)) : zLe a b := by
  unfold zLe at h ⊢
  change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0 at h
  rw [n_zero_add, n_add_comm b.n a.p] at h
  exact h

theorem zLe_total (a b : Z) : zLe a b ∨ zLe b a := n_le_total (a.p + b.n) (b.p + a.n)

theorem zLt_or_ge (a b : Z) : zLt a b ∨ zLe b a := n_lt_or_ge (a.p + b.n) (b.p + a.n)

theorem zLe_of_lt {a b : Z} (h : zLt a b) : zLe a b := Nat.le_of_lt h

theorem zNot_le_of_gt {a b : Z} (h : zLt b a) : ¬ zLe a b := Nat.not_le_of_gt h

theorem zLt_of_le_of_lt {a b c : Z} (h1 : zLe a b) (h2 : zLt b c) : zLt a c := by
  unfold zLe at h1; unfold zLt at h2 ⊢
  apply n_lt_of_add_lt_add_right (c := b.p + b.n)
  rw [n_trans_auxL a.p b.p b.n c.n, n_trans_auxR a.n b.p b.n c.p]
  exact Nat.lt_of_le_of_lt (n_add_le_add_right h1 (b.p + c.n)) (n_add_lt_add_left h2 (b.p + a.n))

theorem zMul_le_mul_of_nonneg_left {k a b : Z} (h : zLe a b) (hk : zLe zZero k) :
    zLe (k * a) (k * b) := by
  have hk' : k.n ≤ k.p := by
    unfold zLe zZero at hk
    change 0 + k.n ≤ k.p + 0 at hk
    rw [n_zero_add] at hk
    exact hk
  rcases n_exists_add_of_le hk' with ⟨d, hd⟩
  unfold zLe at h ⊢
  change (k.p * a.p + k.n * a.n) + (k.p * b.n + k.n * b.p) ≤
         (k.p * b.p + k.n * b.n) + (k.p * a.n + k.n * a.p)
  rw [← hd]
  rw [n_add_add_add_comm ((k.n + d) * a.p) (k.n * a.n) ((k.n + d) * b.n) (k.n * b.p),
      n_add_add_add_comm ((k.n + d) * b.p) (k.n * b.n) ((k.n + d) * a.n) (k.n * a.p)]
  rw [← n_mul_add, ← n_mul_add, ← n_mul_add, ← n_mul_add]
  rw [n_add_mul k.n d (a.p + b.n), n_add_mul k.n d (b.p + a.n), n_add_assoc, n_add_assoc]
  rw [n_add_comm (d * (a.p + b.n)) (k.n * (a.n + b.p))]
  rw [n_add_comm (d * (b.p + a.n)) (k.n * (b.n + a.p))]
  rw [← n_add_assoc, ← n_add_assoc]
  have heq : k.n * (a.p + b.n) + k.n * (a.n + b.p) = k.n * (b.p + a.n) + k.n * (b.n + a.p) := by
    rw [n_add_comm (k.n * (a.p + b.n)), n_add_comm a.n b.p, n_add_comm b.n a.p]
  rw [heq]
  exact n_add_le_add_left (n_mul_le_mul_left d h) _

theorem zMul_le_mul_of_nonneg_right {k a b : Z} (h : zLe a b) (hk : zLe zZero k) :
    zLe (a * k) (b * k) := by
  rw [zMul_comm a k, zMul_comm b k]
  exact zMul_le_mul_of_nonneg_left h hk

theorem zMul_lt_mul_of_pos_left {k a b : Z} (h : zLt a b) (hk : zLt zZero k) :
    zLt (k * a) (k * b) := by
  have hk_le : k.n + 1 ≤ k.p := by
    unfold zLt zZero at hk
    change 0 + k.n < k.p + 0 at hk
    rw [n_zero_add] at hk
    exact hk
  rcases n_exists_add_of_le hk_le with ⟨d, hd⟩
  have hd_eq : k.n + (d + 1) = k.p := by
    rw [n_add_assoc, n_add_comm 1 d] at hd
    exact hd
  unfold zLt at h ⊢
  change (k.p * a.p + k.n * a.n) + (k.p * b.n + k.n * b.p) <
         (k.p * b.p + k.n * b.n) + (k.p * a.n + k.n * a.p)
  rw [← hd_eq]
  rw [n_add_add_add_comm ((k.n + (d + 1)) * a.p) (k.n * a.n) ((k.n + (d + 1)) * b.n) (k.n * b.p),
      n_add_add_add_comm ((k.n + (d + 1)) * b.p) (k.n * b.n) ((k.n + (d + 1)) * a.n) (k.n * a.p)]
  rw [← n_mul_add, ← n_mul_add, ← n_mul_add, ← n_mul_add]
  rw [n_add_mul k.n (d + 1) (a.p + b.n), n_add_mul k.n (d + 1) (b.p + a.n), n_add_assoc, n_add_assoc]
  rw [n_add_comm ((d + 1) * (a.p + b.n)) (k.n * (a.n + b.p))]
  rw [n_add_comm ((d + 1) * (b.p + a.n)) (k.n * (b.n + a.p))]
  rw [← n_add_assoc, ← n_add_assoc]
  have heq : k.n * (a.p + b.n) + k.n * (a.n + b.p) = k.n * (b.p + a.n) + k.n * (b.n + a.p) := by
    rw [n_add_comm (k.n * (a.p + b.n)), n_add_comm a.n b.p, n_add_comm b.n a.p]
  rw [heq]
  exact n_add_lt_add_left (n_mul_lt_mul_of_pos_left h (Nat.zero_lt_succ d)) _

theorem zMul_lt_mul_of_pos_right {k a b : Z} (h : zLt a b) (hk : zLt zZero k) :
    zLt (a * k) (b * k) := by
  rw [zMul_comm a k, zMul_comm b k]
  exact zMul_lt_mul_of_pos_left h hk

theorem zMul_nonneg {a b : Z} (ha : zLe zZero a) (hb : zLe zZero b) : zLe zZero (a * b) := by
  have h := zMul_le_mul_of_nonneg_left hb ha
  rw [zMul_zero] at h
  exact h

theorem zMul_pos {a b : Z} (ha : zLt zZero a) (hb : zLt zZero b) : zLt zZero (a * b) := by
  have h := zMul_lt_mul_of_pos_left hb ha
  rw [zMul_zero] at h
  exact h

theorem zSq_nonneg (a : Z) : zLe zZero (a * a) := by
  cases zLe_total zZero a with
  | inl h => exact zMul_nonneg h h
  | inr h =>
    have hneg : zLe zZero (-a) := zLe_neg h
    have hmul : zLe zZero ((-a) * (-a)) := zMul_nonneg hneg hneg
    rw [zNeg_mul_neg] at hmul
    exact hmul

theorem zLe_of_mul_pos_left {k a b : Z} (hk : zLt zZero k) (h : zLe (k * a) (k * b)) : zLe a b := by
  cases zLt_or_ge b a with
  | inr hab => exact hab
  | inl hba =>
    have hgt : zLt (k * b) (k * a) := zMul_lt_mul_of_pos_left hba hk
    exact False.elim (zNot_le_of_gt hgt h)

theorem zLe_of_mul_pos_right {k a b : Z} (hk : zLt zZero k) (h : zLe (a * k) (b * k)) : zLe a b := by
  rw [zMul_comm a k, zMul_comm b k] at h
  exact zLe_of_mul_pos_left hk h

theorem zEq_of_mul_pos_left {k a b : Z} (hk : zLt zZero k) (h : zEq (k * a) (k * b)) : zEq a b :=
  zEq_antisymm
    (zLe_of_mul_pos_left hk (zLe_of_zEq h))
    (zLe_of_mul_pos_left hk (zLe_of_zEq (zEq_symm h)))

theorem zEq_of_mul_pos_right {k a b : Z} (hk : zLt zZero k) (h : zEq (a * k) (b * k)) : zEq a b :=
  zEq_antisymm
    (zLe_of_mul_pos_right hk (zLe_of_zEq h))
    (zLe_of_mul_pos_right hk (zLe_of_zEq (zEq_symm h)))

theorem zLe_of_sq_le_sq_nonneg {a b : Z} (hb : zLe zZero b) (h : zLe (a * a) (b * b)) : zLe a b := by
  cases zLt_or_ge b a with
  | inr hab => exact hab
  | inl hba =>
    have ha : zLt zZero a := zLt_of_le_of_lt hb hba
    have h1 : zLe (b * b) (b * a) := zMul_le_mul_of_nonneg_left (zLe_of_lt hba) hb
    have h2 : zLt (b * a) (a * a) := zMul_lt_mul_of_pos_right hba ha
    exact False.elim (zNot_le_of_gt (zLt_of_le_of_lt h1 h2) h)

theorem zOfNat_pos {k : Nat} (hk : 0 < k) : zLt zZero (zOfNat k) := by
  unfold zLt zZero zOfNat; exact hk

theorem zOfNat_nonneg (k : Nat) : zLe zZero (zOfNat k) := by
  unfold zLe zZero zOfNat; exact Nat.zero_le k

theorem zEq_zero_of_sq_zero {a : Z} (h : zEq (a * a) zZero) : zEq a zZero := by
  cases zLt_or_ge zZero a with
  | inl hpos =>
    have hlt : zLt zZero (a * a) := zMul_pos hpos hpos
    exact False.elim (zNot_le_of_gt hlt (zLe_of_zEq h))
  | inr hle0 =>
    cases zLt_or_ge a zZero with
    | inl hneg =>
      have hpos : zLt zZero (-a) := by
        unfold zLt zZero at hneg ⊢
        change 0 + a.p < a.n + 0
        rw [n_zero_add]
        rw [n_zero_add] at hneg
        exact hneg
      have hlt : zLt zZero ((-a) * (-a)) := zMul_pos hpos hpos
      rw [zNeg_mul_neg] at hlt
      exact False.elim (zNot_le_of_gt hlt (zLe_of_zEq h))
    | inr hge0 => exact zEq_antisymm hle0 hge0

/-! ## 3. Finite Sums over `Z` (Exact `=` Identities, Zero Axioms) -/

def sumZ : Nat → (Nat → Z) → Z
  | 0, _ => zZero
  | n + 1, f => sumZ n f + f n

theorem sumZ_zero (f : Nat → Z) : sumZ 0 f = zZero := rfl

theorem sumZ_succ (n : Nat) (f : Nat → Z) : sumZ (n + 1) f = sumZ n f + f n := rfl

theorem sumZ_congr {n : Nat} {f g : Nat → Z} (h : ∀ i, i < n → f i = g i) :
    sumZ n f = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumZ_zEq_congr {n : Nat} {f g : Nat → Z} (h : ∀ i, i < n → zEq (f i) (g i)) :
    zEq (sumZ n f) (sumZ n g) := by
  induction n with
  | zero => exact zEq_refl zZero
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ]
    exact zEq_add_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumZ_eq_zero {n : Nat} {f : Nat → Z} (h : ∀ i, i < n → f i = zZero) :
    sumZ n f = zZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), zAdd_zero]

theorem sumZ_zEq_zero {n : Nat} {f : Nat → Z} (h : ∀ i, i < n → zEq (f i) zZero) :
    zEq (sumZ n f) zZero := by
  induction n with
  | zero => exact zEq_refl zZero
  | succ n ih =>
    rw [sumZ_succ]
    have h1 := zEq_add_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))
    rw [zAdd_zero] at h1
    exact h1

theorem sumZ_add (n : Nat) (f g : Nat → Z) :
    sumZ n (fun i => f i + g i) = sumZ n f + sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, sumZ_succ, ih, zAdd_assoc, zAdd_assoc]
    apply congrArg (sumZ n f + ·)
    rw [← zAdd_assoc, zAdd_comm (sumZ n g) (f n), zAdd_assoc]

theorem sumZ_neg (n : Nat) (f : Nat → Z) :
    sumZ n (fun i => -f i) = -sumZ n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih, zNeg_add]

theorem sumZ_sub (n : Nat) (f g : Nat → Z) :
    sumZ n (fun i => f i - g i) = sumZ n f - sumZ n g := by
  rw [zSub_eq_add_neg, ← sumZ_neg, ← sumZ_add]
  rfl

theorem sumZ_mul_left (c : Z) (n : Nat) (f : Nat → Z) :
    sumZ n (fun i => c * f i) = c * sumZ n f := by
  induction n with
  | zero => exact (zMul_zero c).symm
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih, zMul_add]

theorem sumZ_mul_right (n : Nat) (f : Nat → Z) (c : Z) :
    sumZ n (fun i => f i * c) = sumZ n f * c := by
  induction n with
  | zero => exact (zZero_mul c).symm
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ, ih, zAdd_mul]

theorem sumZ_nonneg {n : Nat} {f : Nat → Z} (h : ∀ i, i < n → zLe zZero (f i)) :
    zLe zZero (sumZ n f) := by
  induction n with
  | zero => exact zLe_refl zZero
  | succ n ih =>
    rw [sumZ_succ]
    have h1 := zLe_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))
    rw [zAdd_zero] at h1
    exact h1

theorem sumZ_le {n : Nat} {f g : Nat → Z} (h : ∀ i, i < n → zLe (f i) (g i)) :
    zLe (sumZ n f) (sumZ n g) := by
  induction n with
  | zero => exact zLe_refl zZero
  | succ n ih =>
    rw [sumZ_succ, sumZ_succ]
    exact zLe_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumZ_swap (m n : Nat) (f : Nat → Nat → Z) :
    sumZ m (fun i => sumZ n (fun j => f i j)) =
    sumZ n (fun j => sumZ m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    exact sumZ_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    rw [sumZ_succ, ih, ← sumZ_add]
    rfl

theorem sumZ_eq_zero_of_nonneg {n : Nat} {f : Nat → Z}
    (hnn : ∀ i, i < n → zLe zZero (f i)) (hsum : zEq (sumZ n f) zZero) :
    ∀ i, i < n → zEq (f i) zZero := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [sumZ_succ] at hsum
    have hs_nn : zLe zZero (sumZ n f) := sumZ_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
    have hn_nn : zLe zZero (f n) := hnn n (Nat.lt_succ_self n)
    have hfn_le : zLe (f n) zZero := by
      have h1 : zLe (zZero + f n) (sumZ n f + f n) := zLe_add hs_nn (zLe_refl (f n))
      rw [zZero_add] at h1
      exact zLe_of_zEq_right h1 hsum
    have hfn_eq : zEq (f n) zZero := zEq_antisymm hfn_le hn_nn
    have hs_eq : zEq (sumZ n f) zZero := by
      have h1 : zEq (sumZ n f + f n) (sumZ n f + zZero) := zEq_add_congr (zEq_refl _) hfn_eq
      rw [zAdd_zero] at h1
      exact zEq_trans (zEq_symm h1) hsum
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih (fun j hj => hnn j (Nat.lt_succ_of_lt hj)) hs_eq i hlt
    | inr heq => rw [heq]; exact hfn_eq

theorem sumZ_single (n k : Nat) (hk : k < n) (v : Z) :
    sumZ n (fun i => if i = k then v else zZero) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [sumZ_succ]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt =>
      have hne : n ≠ k := Nat.ne_of_gt hlt
      rw [ih hlt, z_ite_neg hne, zAdd_zero]
    | inr heq =>
      subst heq
      have hz : sumZ k (fun i => if i = k then v else zZero) = zZero :=
        sumZ_eq_zero (fun i hi => z_ite_neg (Nat.ne_of_lt hi))
      rw [hz, z_ite_pos rfl, zZero_add]

theorem sumZ_shift_succ (n : Nat) (f : Nat → Z) :
    sumZ (n + 1) f = f 0 + sumZ n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    rw [sumZ_succ, sumZ_zero, sumZ_zero, zZero_add, zAdd_zero]
  | succ n ih =>
    rw [sumZ_succ, ih, sumZ_succ, zAdd_assoc]

/-! ## 4. Constructive Ordered Field `QRat` (Zero Quotients, Zero Axioms) -/

structure QRat where
  num : Z
  den : Nat
  den_pos : 0 < den

def qOfZ (z : Z) : QRat := ⟨z, 1, Nat.zero_lt_one⟩
def qOfNat (k : Nat) : QRat := qOfZ (zOfNat k)
def qZero : QRat := qOfZ zZero
def qOne : QRat := qOfZ zOne

def qAdd (a b : QRat) : QRat :=
  ⟨a.num * zOfNat b.den + b.num * zOfNat a.den, a.den * b.den, n_mul_pos a.den_pos b.den_pos⟩

def qSub (a b : QRat) : QRat :=
  ⟨a.num * zOfNat b.den - b.num * zOfNat a.den, a.den * b.den, n_mul_pos a.den_pos b.den_pos⟩

def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, n_mul_pos a.den_pos b.den_pos⟩

def qSq (a : QRat) : QRat := qMul a a

def qSmul (c : Z) (a : QRat) : QRat := ⟨c * a.num, a.den, a.den_pos⟩

def qSmulNat (c : Nat) (a : QRat) : QRat := qSmul (zOfNat c) a

def qDivPos (a : QRat) (d : Nat) (hd : 0 < d) : QRat :=
  ⟨a.num, a.den * d, n_mul_pos a.den_pos hd⟩

def qEq (a b : QRat) : Prop := zEq (a.num * zOfNat b.den) (b.num * zOfNat a.den)
def qLe (a b : QRat) : Prop := zLe (a.num * zOfNat b.den) (b.num * zOfNat a.den)
def qLt (a b : QRat) : Prop := zLt (a.num * zOfNat b.den) (b.num * zOfNat a.den)

def qScaled (K : Nat) (a : QRat) (z : Z) : Prop :=
  zEq (z * zOfNat a.den) (a.num * zOfNat K)

theorem qScaled_of_dvd {K : Nat} (a : QRat) (hd : a.den ∣ K) :
    ∃ z : Z, qScaled K a z := by
  rcases hd with ⟨m, hm⟩
  refine ⟨a.num * zOfNat m, ?_⟩
  unfold qScaled
  rw [zMul_assoc, ← zOfNat_mul, n_mul_comm m a.den, ← hm]
  exact zEq_refl _

theorem qScaled_zero (K : Nat) : qScaled K qZero zZero := by
  unfold qScaled qZero qOfZ
  rw [zZero_mul, zZero_mul]
  exact zEq_refl zZero

theorem qScaled_add {K : Nat} {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qScaled K (qAdd a b) (za + zb) := by
  unfold qScaled at ha hb ⊢
  unfold qAdd; dsimp only
  rw [zOfNat_mul, zAdd_mul, zAdd_mul]
  have e1 : za * (zOfNat a.den * zOfNat b.den) = (za * zOfNat a.den) * zOfNat b.den :=
    (zMul_assoc _ _ _).symm
  have e2 : zb * (zOfNat a.den * zOfNat b.den) = (zb * zOfNat b.den) * zOfNat a.den := by
    rw [zMul_comm (zOfNat a.den) (zOfNat b.den), ← zMul_assoc]
  have e3 : a.num * zOfNat b.den * zOfNat K = (a.num * zOfNat K) * zOfNat b.den := by
    rw [zMul_assoc, zMul_comm (zOfNat b.den) (zOfNat K), ← zMul_assoc]
  have e4 : b.num * zOfNat a.den * zOfNat K = (b.num * zOfNat K) * zOfNat a.den := by
    rw [zMul_assoc, zMul_comm (zOfNat a.den) (zOfNat K), ← zMul_assoc]
  rw [e1, e2, e3, e4]
  exact zEq_add_congr (zEq_mul_right_congr ha _) (zEq_mul_right_congr hb _)

theorem qScaled_sub {K : Nat} {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qScaled K (qSub a b) (za - zb) := by
  unfold qScaled at ha hb ⊢
  unfold qSub; dsimp only
  rw [zOfNat_mul, zSub_mul, zSub_mul]
  have e1 : za * (zOfNat a.den * zOfNat b.den) = (za * zOfNat a.den) * zOfNat b.den :=
    (zMul_assoc _ _ _).symm
  have e2 : zb * (zOfNat a.den * zOfNat b.den) = (zb * zOfNat b.den) * zOfNat a.den := by
    rw [zMul_comm (zOfNat a.den) (zOfNat b.den), ← zMul_assoc]
  have e3 : a.num * zOfNat b.den * zOfNat K = (a.num * zOfNat K) * zOfNat b.den := by
    rw [zMul_assoc, zMul_comm (zOfNat b.den) (zOfNat K), ← zMul_assoc]
  have e4 : b.num * zOfNat a.den * zOfNat K = (b.num * zOfNat K) * zOfNat a.den := by
    rw [zMul_assoc, zMul_comm (zOfNat a.den) (zOfNat K), ← zMul_assoc]
  rw [e1, e2, e3, e4]
  exact zEq_sub_congr (zEq_mul_right_congr ha _) (zEq_mul_right_congr hb _)

theorem qScaled_smul {K : Nat} (c : Z) {a : QRat} {za : Z}
    (ha : qScaled K a za) :
    qScaled K (qSmul c a) (c * za) := by
  unfold qScaled at ha ⊢
  unfold qSmul; dsimp only
  rw [zMul_assoc, zMul_assoc]
  exact zEq_mul_left_congr c ha

theorem qScaled_mul {K : Nat} {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) :
    qScaled (K * K) (qMul a b) (za * zb) := by
  unfold qScaled at ha hb ⊢
  unfold qMul; dsimp only
  rw [zOfNat_mul, zOfNat_mul,
      zMul4_swap za zb (zOfNat a.den) (zOfNat b.den),
      zMul4_swap a.num b.num (zOfNat K) (zOfNat K)]
  exact zEq_mul_congr ha hb

theorem qScaled_sq {K : Nat} {a : QRat} {za : Z}
    (ha : qScaled K a za) :
    qScaled (K * K) (qSq a) (za * za) :=
  qScaled_mul ha ha

theorem qScaled_scale_up {K : Nat} (d : Nat) {a : QRat} {za : Z}
    (ha : qScaled K a za) :
    qScaled (K * d) a (za * zOfNat d) := by
  unfold qScaled at ha ⊢
  rw [zOfNat_mul, zMul_assoc, zMul_comm (zOfNat d) (zOfNat a.den), ← zMul_assoc, ← zMul_assoc]
  exact zEq_mul_right_congr ha (zOfNat d)

theorem qScaled_divPos {K d : Nat} {a : QRat} {za : Z}
    (ha : qScaled K a za) (hd : 0 < d) :
    qScaled (K * d) (qDivPos a d hd) za := by
  unfold qScaled at ha ⊢
  unfold qDivPos; dsimp only
  rw [zOfNat_mul, zOfNat_mul, ← zMul_assoc, ← zMul_assoc]
  exact zEq_mul_right_congr ha (zOfNat d)

theorem qEq_of_qScaled {K : Nat} (hK : 0 < K) {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) (heq : zEq za zb) :
    qEq a b := by
  unfold qScaled at ha hb
  unfold qEq
  have hKpos : zLt zZero (zOfNat K) := zOfNat_pos hK
  apply zEq_of_mul_pos_right hKpos
  have e1 : (a.num * zOfNat b.den) * zOfNat K = (a.num * zOfNat K) * zOfNat b.den := by
    rw [zMul_assoc, zMul_comm (zOfNat b.den) (zOfNat K), ← zMul_assoc]
  have e2 : (b.num * zOfNat a.den) * zOfNat K = (b.num * zOfNat K) * zOfNat a.den := by
    rw [zMul_assoc, zMul_comm (zOfNat a.den) (zOfNat K), ← zMul_assoc]
  rw [e1, e2]
  have hL := zEq_mul_right_congr (zEq_symm ha) (zOfNat b.den)
  have hR := zEq_mul_right_congr hb (zOfNat a.den)
  have hM : zEq ((za * zOfNat a.den) * zOfNat b.den) ((zb * zOfNat b.den) * zOfNat a.den) := by
    rw [zMul_assoc, zMul_assoc, zMul_comm (zOfNat b.den) (zOfNat a.den)]
    exact zEq_mul_right_congr heq (zOfNat a.den * zOfNat b.den)
  exact zEq_trans hL (zEq_trans hM hR)

theorem qScaled_eq_of_qEq {K : Nat} {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) (heq : qEq a b) :
    zEq za zb := by
  unfold qScaled at ha hb
  unfold qEq at heq
  have ha_pos : zLt zZero (zOfNat a.den) := zOfNat_pos a.den_pos
  have hb_pos : zLt zZero (zOfNat b.den) := zOfNat_pos b.den_pos
  apply zEq_of_mul_pos_right (zMul_pos ha_pos hb_pos)
  have e1 : za * (zOfNat a.den * zOfNat b.den) = (za * zOfNat a.den) * zOfNat b.den :=
    (zMul_assoc _ _ _).symm
  have e2 : zb * (zOfNat a.den * zOfNat b.den) = (zb * zOfNat b.den) * zOfNat a.den := by
    rw [zMul_comm (zOfNat a.den) (zOfNat b.den), ← zMul_assoc]
  have e3 : (a.num * zOfNat K) * zOfNat b.den = (a.num * zOfNat b.den) * zOfNat K := by
    rw [zMul_assoc, zMul_comm (zOfNat K) (zOfNat b.den), ← zMul_assoc]
  have e4 : (b.num * zOfNat K) * zOfNat a.den = (b.num * zOfNat a.den) * zOfNat K := by
    rw [zMul_assoc, zMul_comm (zOfNat K) (zOfNat a.den), ← zMul_assoc]
  rw [e1, e2]
  have h1 := zEq_mul_right_congr ha (zOfNat b.den)
  have h2 := zEq_mul_right_congr (zEq_symm hb) (zOfNat a.den)
  rw [e3] at h1
  rw [e4] at h2
  exact zEq_trans h1 (zEq_trans (zEq_mul_right_congr heq (zOfNat K)) h2)

theorem qLe_of_qScaled {K : Nat} (hK : 0 < K) {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) (hle : zLe za zb) :
    qLe a b := by
  unfold qScaled at ha hb
  unfold qLe
  have hKpos : zLt zZero (zOfNat K) := zOfNat_pos hK
  have hab_nn : zLe zZero (zOfNat a.den * zOfNat b.den) :=
    zMul_nonneg (zOfNat_nonneg a.den) (zOfNat_nonneg b.den)
  apply zLe_of_mul_pos_right hKpos
  have e1 : (a.num * zOfNat b.den) * zOfNat K = (a.num * zOfNat K) * zOfNat b.den := by
    rw [zMul_assoc, zMul_comm (zOfNat b.den) (zOfNat K), ← zMul_assoc]
  have e2 : (b.num * zOfNat a.den) * zOfNat K = (b.num * zOfNat K) * zOfNat a.den := by
    rw [zMul_assoc, zMul_comm (zOfNat a.den) (zOfNat K), ← zMul_assoc]
  rw [e1, e2]
  have hL := zEq_mul_right_congr (zEq_symm ha) (zOfNat b.den)
  have hR := zEq_mul_right_congr hb (zOfNat a.den)
  have hM : zLe ((za * zOfNat a.den) * zOfNat b.den) ((zb * zOfNat b.den) * zOfNat a.den) := by
    rw [zMul_assoc, zMul_assoc, zMul_comm (zOfNat b.den) (zOfNat a.den)]
    exact zMul_le_mul_of_nonneg_right hle hab_nn
  exact zLe_of_zEq_left hL (zLe_of_zEq_right hM hR)

theorem qScaled_le_of_qLe {K : Nat} {a b : QRat} {za zb : Z}
    (ha : qScaled K a za) (hb : qScaled K b zb) (hle : qLe a b) :
    zLe za zb := by
  unfold qScaled at ha hb
  unfold qLe at hle
  have ha_pos : zLt zZero (zOfNat a.den) := zOfNat_pos a.den_pos
  have hb_pos : zLt zZero (zOfNat b.den) := zOfNat_pos b.den_pos
  have hK_nn : zLe zZero (zOfNat K) := zOfNat_nonneg K
  apply zLe_of_mul_pos_right (zMul_pos ha_pos hb_pos)
  have e1 : za * (zOfNat a.den * zOfNat b.den) = (za * zOfNat a.den) * zOfNat b.den :=
    (zMul_assoc _ _ _).symm
  have e2 : zb * (zOfNat a.den * zOfNat b.den) = (zb * zOfNat b.den) * zOfNat a.den := by
    rw [zMul_comm (zOfNat a.den) (zOfNat b.den), ← zMul_assoc]
  have e3 : (a.num * zOfNat K) * zOfNat b.den = (a.num * zOfNat b.den) * zOfNat K := by
    rw [zMul_assoc, zMul_comm (zOfNat K) (zOfNat b.den), ← zMul_assoc]
  have e4 : (b.num * zOfNat K) * zOfNat a.den = (b.num * zOfNat a.den) * zOfNat K := by
    rw [zMul_assoc, zMul_comm (zOfNat K) (zOfNat a.den), ← zMul_assoc]
  rw [e1, e2]
  have h1 := zEq_mul_right_congr ha (zOfNat b.den)
  have h2 := zEq_mul_right_congr (zEq_symm hb) (zOfNat a.den)
  rw [e3] at h1
  rw [e4] at h2
  exact zLe_of_zEq_left h1 (zLe_of_zEq_right (zMul_le_mul_of_nonneg_right hle hK_nn) h2)

def qSum : Nat → (Nat → QRat) → QRat
  | 0, _ => qZero
  | n + 1, f => qAdd (qSum n f) (f n)

theorem qScaled_qSum (K n : Nat) (f : Nat → QRat) (g : Nat → Z)
    (h : ∀ i, i < n → qScaled K (f i) (g i)) :
    qScaled K (qSum n f) (sumZ n g) := by
  induction n with
  | zero => exact qScaled_zero K
  | succ n ih =>
    unfold qSum sumZ
    exact qScaled_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

def qDenProd : Nat → (Nat → QRat) → Nat
  | 0, _ => 1
  | n + 1, f => qDenProd n f * (f n).den

theorem qDenProd_pos (n : Nat) (f : Nat → QRat) : 0 < qDenProd n f := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact n_mul_pos ih (f n).den_pos

theorem qDenProd_dvd (n : Nat) (f : Nat → QRat) :
    ∀ i, i < n → (f i).den ∣ qDenProd n f := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact n_dvd_mul_right_of_dvd (ih i hlt) (f n).den
    | inr heq => rw [heq]; exact n_dvd_mul_left (f n).den (qDenProd n f)

def qMatDenProd (n : Nat) (D : Nat → Nat → QRat) : Nat :=
  qDenProd n (fun u => ⟨zZero, qDenProd n (fun v => D u v), qDenProd_pos n (fun v => D u v)⟩)

theorem qMatDenProd_pos (n : Nat) (D : Nat → Nat → QRat) : 0 < qMatDenProd n D :=
  qDenProd_pos n _

theorem qMatDenProd_dvd (n : Nat) (D : Nat → Nat → QRat) (u v : Nat) (hu : u < n) (hv : v < n) :
    (D u v).den ∣ qMatDenProd n D := by
  have h1 : (D u v).den ∣ qDenProd n (fun w => D u w) := qDenProd_dvd n (fun w => D u w) v hv
  have h2 : qDenProd n (fun w => D u w) ∣ qMatDenProd n D :=
    qDenProd_dvd n (fun x => ⟨zZero, qDenProd n (fun y => D x y), qDenProd_pos n (fun y => D x y)⟩) u hu
  exact n_dvd_trans h1 h2

end HdxLocalToGlobalCat0.Core
