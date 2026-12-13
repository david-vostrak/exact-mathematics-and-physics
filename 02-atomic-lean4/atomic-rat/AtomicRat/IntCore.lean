/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák.

AtomicRat.IntCore
-----------------
Constructive, 100% literal-`[]` (zero `propext`, zero `Quot.sound`, zero `Classical.choice`)
`Nat` and `Int` arithmetic, order, Euclidean division, and floor-division kernel
built strictly on Lean 4 `Init` (zero Mathlib).
-/

namespace AtomicRat
namespace IntCore

/-! ## Section 1: Literal-`[]` `Nat` Primitives & Constructive Deciders -/

theorem nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem nat_succ_add (m n : Nat) : Nat.succ m + n = Nat.succ (m + n) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem nat_add_comm (m n : Nat) : m + n = n + m := Nat.add_comm m n
theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := Nat.add_assoc a b c
theorem nat_mul_comm (m n : Nat) : m * n = n * m := Nat.mul_comm m n
theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add c a b, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, nat_mul_add]

theorem nat_mul_one (n : Nat) : n * 1 = n := nat_zero_add n

theorem nat_one_mul (n : Nat) : 1 * n = n := by
  rw [nat_mul_comm 1 n, nat_mul_one n]

theorem nat_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem nat_zero_mul (n : Nat) : 0 * n = 0 := by
  rw [nat_mul_comm 0 n]; rfl

theorem nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => exact Eq.symm (nat_mul_one (a ^ m))
  | succ k ih =>
    change a ^ (m + k) * a = a ^ m * (a ^ k * a)
    rw [ih, nat_mul_assoc]

theorem nat_sub_zero (n : Nat) : n - 0 = n := rfl

theorem nat_zero_sub (n : Nat) : 0 - n = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.pred ih

theorem nat_succ_sub_succ (m n : Nat) : Nat.succ m - Nat.succ n = m - n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.pred ih

theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => nomatch h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub b
  | a + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ]
    exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

theorem nat_add_sub_add_right (a b k : Nat) : (a + k) - (b + k) = a - b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (a + k) - Nat.succ (b + k) = a - b
    rw [nat_succ_sub_succ, ih]

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  apply nat_le_of_add_le_add_right (c := c)
  rw [nat_add_comm a c, nat_add_comm b c]
  exact h

/-- Type-level constructive ordering decider (avoids `Decidable` / `propext`). -/
def natLtOrGe : (a b : Nat) → PSum (a < b) (b ≤ a)
  | 0, 0 => PSum.inr (Nat.le_refl 0)
  | 0, b + 1 => PSum.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => PSum.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
    match natLtOrGe a b with
    | PSum.inl h => PSum.inl (Nat.succ_lt_succ h)
    | PSum.inr h => PSum.inr (Nat.succ_le_succ h)

/-- Type-level constructive equality decider on `Nat`. -/
def natEqDec : (a b : Nat) → PSum (a = b) (a ≠ b)
  | 0, 0 => PSum.inl rfl
  | 0, _ + 1 => PSum.inr (fun h => Nat.noConfusion h)
  | _ + 1, 0 => PSum.inr (fun h => Nat.noConfusion h)
  | a + 1, b + 1 =>
    match natEqDec a b with
    | PSum.inl h => PSum.inl (congrArg Nat.succ h)
    | PSum.inr h => PSum.inr (fun heq => h (Nat.succ.inj heq))

theorem nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match natLtOrGe a b with
  | PSum.inl h => Or.inl h
  | PSum.inr h => Or.inr h

theorem nat_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_trans (Nat.le_succ a) h

theorem nat_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  have hsub1 : a - b = 0 := nat_sub_eq_zero_of_le h1
  have hsub2 := nat_sub_add_cancel h2
  rw [hsub1, nat_zero_add] at hsub2
  exact Eq.symm hsub2

theorem nat_lt_irrefl {a : Nat} (h : a < a) : False := by
  induction a with
  | zero => exact nomatch h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => nat_lt_irrefl (Nat.le_trans hlt h)

theorem nat_add_le_add_right {a b : Nat} (c : Nat) (h : a ≤ b) : a + c ≤ b + c :=
  Nat.add_le_add h (Nat.le_refl c)

theorem nat_add_le_add_left {a b : Nat} (c : Nat) (h : a ≤ b) : c + a ≤ c + b :=
  Nat.add_le_add (Nat.le_refl c) h

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.succ.inj h)

theorem nat_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  apply nat_add_right_cancel (c := c)
  rw [nat_add_comm a c, nat_add_comm b c]
  exact h

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact nomatch ha
  | succ a' =>
    cases b with
    | zero => exact nomatch hb
    | succ b' =>
      change 0 < Nat.succ a' * b' + Nat.succ a'
      exact Nat.zero_lt_succ _

theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero => rw [nat_zero_mul, nat_zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [nat_add_mul, nat_add_mul, nat_one_mul, nat_one_mul]
    exact Nat.add_le_add ih h

theorem nat_mul_le_mul_right (c : Nat) {a b : Nat} (h : a ≤ b) : a * c ≤ b * c := by
  rw [nat_mul_comm a c, nat_mul_comm b c]
  exact nat_mul_le_mul_left c h

theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right c h1) (nat_mul_le_mul_left b h2)

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  cases natLtOrGe b a with
  | inr hle => exact hle
  | inl hlt =>
    have hgt : b * c < a * c := by
      have h1 : b + 1 ≤ a := hlt
      have h2 := nat_mul_le_mul_right c h1
      rw [nat_add_mul, nat_one_mul] at h2
      exact Nat.le_trans (nat_add_le_add_left (b * c) hc) h2
    exact False.elim (nat_not_lt_of_ge h hgt)

/-- Constructive Euclidean division `(quot, rem)` via pure structural recursion. -/
def natDivMod (n d : Nat) : Nat × Nat :=
  match n with
  | 0 => (0, 0)
  | k + 1 =>
    let qr := natDivMod k d
    match natLtOrGe (qr.2 + 1) d with
    | PSum.inl _ => (qr.1, qr.2 + 1)
    | PSum.inr _ => (qr.1 + 1, 0)

theorem natDivMod_spec (n d : Nat) (hd : 0 < d) :
    (natDivMod n d).1 * d + (natDivMod n d).2 = n ∧ (natDivMod n d).2 < d := by
  induction n with
  | zero =>
    exact ⟨by change 0 * d + 0 = 0; rw [nat_zero_mul], hd⟩
  | succ k ih =>
    dsimp only [natDivMod]
    cases hcmp : natLtOrGe ((natDivMod k d).2 + 1) d with
    | inl hlt =>
      refine ⟨?_, hlt⟩
      change (natDivMod k d).1 * d + ((natDivMod k d).2 + 1) = k + 1
      rw [← nat_add_assoc, ih.1]
    | inr hge =>
      refine ⟨?_, hd⟩
      have heq : (natDivMod k d).2 + 1 = d := nat_le_antisymm ih.2 hge
      change ((natDivMod k d).1 + 1) * d + 0 = k + 1
      have h1 : ((natDivMod k d).1 + 1) * d = (natDivMod k d).1 * d + d := by
        rw [nat_add_mul, nat_one_mul]
      have h2 : (natDivMod k d).1 * d + d = (natDivMod k d).1 * d + ((natDivMod k d).2 + 1) :=
        congrArg ((natDivMod k d).1 * d + ·) (Eq.symm heq)
      rw [h1, h2, ← nat_add_assoc, ih.1]

/-! ## Section 2: Literal-`[]` `Int` Ring & Order via `subNatNat` Normal Forms -/

theorem subNatNat_of_le {m n : Nat} (h : n ≤ m) :
    Int.subNatNat m n = Int.ofNat (m - n) := by
  unfold Int.subNatNat
  rw [nat_sub_eq_zero_of_le h]

theorem subNatNat_of_lt {m n : Nat} (h : m < n) :
    Int.subNatNat m n = Int.negSucc (n - m - 1) := by
  unfold Int.subNatNat
  have h1 : 1 ≤ n - m := by
    apply nat_le_of_add_le_add_right (c := m)
    rw [nat_sub_add_cancel (nat_le_of_lt h), nat_add_comm 1 m]
    exact h
  generalize hk : n - m = k
  rw [hk] at h1
  cases k with
  | zero => exact nomatch h1
  | succ _ => rfl

theorem subNatNat_of_add_right (a b k : Nat) :
    Int.subNatNat (a + k) (b + k) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [nat_add_sub_add_right b a k, nat_add_sub_add_right a b k]

theorem subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  rw [← subNatNat_of_add_right a b d, h, nat_add_comm b d, subNatNat_of_add_right c d b]

theorem int_eq_subNatNat (x : Int) : ∃ a b : Nat, x = Int.subNatNat a b := by
  cases x with
  | ofNat n =>
    refine ⟨n, 0, ?_⟩
    rw [subNatNat_of_le (Nat.zero_le n), nat_sub_zero]
  | negSucc n =>
    refine ⟨0, n + 1, ?_⟩
    unfold Int.subNatNat
    rw [nat_sub_zero]

theorem negOfNat_eq_subNatNat (n : Nat) : Int.negOfNat n = Int.subNatNat 0 n := by
  cases n with
  | zero => rfl
  | succ _ => unfold Int.negOfNat Int.subNatNat; rw [nat_sub_zero]

theorem subNatNat_neg (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  cases nat_lt_or_ge a b with
  | inr hba =>
    rw [subNatNat_of_le hba]
    change Int.negOfNat (a - b) = Int.subNatNat b a
    rw [negOfNat_eq_subNatNat]
    apply subNatNat_eq_of_add_eq
    rw [nat_zero_add, nat_add_comm b (a - b)]
    exact Eq.symm (nat_sub_add_cancel hba)
  | inl haltb =>
    rw [subNatNat_of_lt haltb]
    change Int.ofNat ((b - a - 1).succ) = Int.subNatNat b a
    have h1 : 1 ≤ b - a := by
      apply nat_le_of_add_le_add_right (c := a)
      rw [nat_sub_add_cancel (nat_le_of_lt haltb), nat_add_comm 1 a]
      exact haltb
    rw [subNatNat_of_le (nat_le_of_lt haltb)]
    exact congrArg Int.ofNat (nat_sub_add_cancel h1)

theorem subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases nat_lt_or_ge a b with
  | inr hba =>
    rw [subNatNat_of_le hba]
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      change Int.ofNat ((a - b) + (c - d)) = Int.subNatNat (a + c) (b + d)
      have hof : Int.ofNat ((a - b) + (c - d)) = Int.subNatNat ((a - b) + (c - d)) 0 := by
        rw [subNatNat_of_le (Nat.zero_le _), nat_sub_zero]
      rw [hof]
      apply subNatNat_eq_of_add_eq
      rw [nat_add_comm ((a - b) + (c - d)) (b + d), nat_add_assoc b d,
          nat_add_comm d ((a - b) + (c - d)), nat_add_assoc (a - b) (c - d) d,
          nat_sub_add_cancel hdc, ← nat_add_assoc b (a - b) c,
          nat_add_comm b (a - b), nat_sub_add_cancel hba]
      rfl
    | inl hcltd =>
      rw [subNatNat_of_lt hcltd]
      change Int.subNatNat (a - b) ((d - c - 1).succ) = Int.subNatNat (a + c) (b + d)
      have h1 : 1 ≤ d - c := by
        apply nat_le_of_add_le_add_right (c := c)
        rw [nat_sub_add_cancel (nat_le_of_lt hcltd), nat_add_comm 1 c]
        exact hcltd
      have h2 : (d - c - 1).succ = d - c := nat_sub_add_cancel h1
      rw [h2]
      apply subNatNat_eq_of_add_eq
      rw [← nat_add_assoc (a - b) b d, nat_sub_add_cancel hba,
          nat_add_assoc a c (d - c), nat_add_comm c (d - c), nat_sub_add_cancel (nat_le_of_lt hcltd)]
  | inl haltb =>
    rw [subNatNat_of_lt haltb]
    have h1 : 1 ≤ b - a := by
      apply nat_le_of_add_le_add_right (c := a)
      rw [nat_sub_add_cancel (nat_le_of_lt haltb), nat_add_comm 1 a]
      exact haltb
    have h2 : (b - a - 1).succ = b - a := nat_sub_add_cancel h1
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      change Int.subNatNat (c - d) ((b - a - 1).succ) = Int.subNatNat (a + c) (b + d)
      rw [h2]
      apply subNatNat_eq_of_add_eq
      rw [nat_add_comm b d, ← nat_add_assoc (c - d) d b, nat_sub_add_cancel hdc,
          nat_add_comm c b, nat_add_comm a c, nat_add_assoc c a (b - a),
          nat_add_comm a (b - a), nat_sub_add_cancel (nat_le_of_lt haltb), nat_add_comm c b]
    | inl hcltd =>
      rw [subNatNat_of_lt hcltd]
      have h3 : 1 ≤ d - c := by
        apply nat_le_of_add_le_add_right (c := c)
        rw [nat_sub_add_cancel (nat_le_of_lt hcltd), nat_add_comm 1 c]
        exact hcltd
      have h4 : (d - c - 1).succ = d - c := nat_sub_add_cancel h3
      change Int.negSucc (((b - a - 1) + (d - c - 1)).succ) = Int.subNatNat (a + c) (b + d)
      have hns : Int.negSucc (((b - a - 1) + (d - c - 1)).succ) =
                 Int.subNatNat 0 ((b - a - 1).succ + (d - c - 1).succ) := by
        have hs : (b - a - 1).succ + (d - c - 1).succ = (((b - a - 1) + (d - c - 1)).succ).succ := by
          change ((b - a - 1).succ + (d - c - 1)).succ = _
          rw [nat_succ_add]
        rw [hs]; unfold Int.subNatNat; rw [nat_sub_zero]
      rw [hns, h2, h4]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add, nat_add_assoc a c ((b - a) + (d - c)),
          ← nat_add_assoc c (b - a) (d - c), nat_add_comm c (b - a),
          nat_add_assoc (b - a) c (d - c), nat_add_comm c (d - c),
          nat_sub_add_cancel (nat_le_of_lt hcltd),
          ← nat_add_assoc a (b - a) d, nat_add_comm a (b - a),
          nat_sub_add_cancel (nat_le_of_lt haltb)]

theorem subNatNat_mul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  have hof : ∀ n : Nat, Int.ofNat n = Int.subNatNat n 0 := fun n => by
    rw [subNatNat_of_le (Nat.zero_le n), nat_sub_zero]
  cases nat_lt_or_ge a b with
  | inr hba =>
    rw [subNatNat_of_le hba]
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      change Int.ofNat ((a - b) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [hof]
      apply subNatNat_eq_of_add_eq
      have ha : a = (a - b) + b := Eq.symm (nat_sub_add_cancel hba)
      have hc : c = (c - d) + d := Eq.symm (nat_sub_add_cancel hdc)
      let x := a - b; let y := c - d
      change x * y + (a * d + b * c) = (a * c + b * d) + 0
      rw [ha, hc]
      change x * y + ((x + b) * d + b * (y + d)) = ((x + b) * (y + d) + b * d) + 0
      rw [nat_add_mul, nat_mul_add, nat_add_mul, nat_mul_add, nat_mul_add]
      change x * y + (x * d + b * d + (b * y + b * d)) = x * y + x * d + (b * y + b * d) + b * d
      rw [nat_add_assoc (x * y) (x * d) (b * y + b * d),
          nat_add_assoc (x * y) (x * d + (b * y + b * d)) (b * d)]
      congr 1
      rw [nat_add_assoc (x * d) (b * d) (b * y + b * d),
          nat_add_assoc (x * d) (b * y + b * d) (b * d),
          nat_add_comm (b * d) (b * y + b * d)]
    | inl hcltd =>
      rw [subNatNat_of_lt hcltd]
      have h1 : 1 ≤ d - c := by
        apply nat_le_of_add_le_add_right (c := c)
        rw [nat_sub_add_cancel (nat_le_of_lt hcltd), nat_add_comm 1 c]
        exact hcltd
      have h2 : (d - c - 1).succ = d - c := nat_sub_add_cancel h1
      change Int.negOfNat ((a - b) * (d - c - 1).succ) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [h2, negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have ha : a = (a - b) + b := Eq.symm (nat_sub_add_cancel hba)
      have hd : d = (d - c) + c := Eq.symm (nat_sub_add_cancel (nat_le_of_lt hcltd))
      let x := a - b; let y := d - c
      change a * d + b * c = (a * c + b * d) + x * y
      rw [ha, hd]
      change (x + b) * (y + c) + b * c = ((x + b) * c + b * (y + c)) + x * y
      rw [nat_add_mul, nat_mul_add, nat_mul_add, nat_add_mul]
      rw [nat_add_assoc (x * y) (x * c) (b * y + b * c),
          nat_add_assoc (x * y) (x * c + (b * y + b * c)) (b * c),
          nat_add_comm (x * y)]
      congr 1
      rw [nat_add_assoc (x * c) (b * y + b * c) (b * c),
          nat_add_comm (b * y + b * c) (b * c),
          ← nat_add_assoc (x * c) (b * c) (b * y + b * c)]
  | inl haltb =>
    rw [subNatNat_of_lt haltb]
    have h1 : 1 ≤ b - a := by
      apply nat_le_of_add_le_add_right (c := a)
      rw [nat_sub_add_cancel (nat_le_of_lt haltb), nat_add_comm 1 a]
      exact haltb
    have h2 : (b - a - 1).succ = b - a := nat_sub_add_cancel h1
    cases nat_lt_or_ge c d with
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      change Int.negOfNat ((b - a - 1).succ * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [h2, negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have hb : b = (b - a) + a := Eq.symm (nat_sub_add_cancel (nat_le_of_lt haltb))
      have hc : c = (c - d) + d := Eq.symm (nat_sub_add_cancel hdc)
      let x := b - a; let y := c - d
      change a * d + b * c = (a * c + b * d) + x * y
      rw [hb, hc]
      change a * d + (x + a) * (y + d) = (a * (y + d) + (x + a) * d) + x * y
      rw [nat_add_mul, nat_mul_add, nat_mul_add, nat_add_mul]
      rw [nat_add_comm (a * d), nat_add_assoc (x * y) (x * d) (a * y + a * d),
          nat_add_assoc (x * y) (x * d + (a * y + a * d)) (a * d),
          nat_add_comm (x * y)]
      congr 1
      rw [nat_add_assoc (x * d) (a * y + a * d) (a * d),
          nat_add_comm (x * d) (a * y + a * d + a * d),
          nat_add_assoc (a * y + a * d) (a * d) (x * d),
          nat_add_comm (a * d) (x * d)]
    | inl hcltd =>
      rw [subNatNat_of_lt hcltd]
      have h3 : 1 ≤ d - c := by
        apply nat_le_of_add_le_add_right (c := c)
        rw [nat_sub_add_cancel (nat_le_of_lt hcltd), nat_add_comm 1 c]
        exact hcltd
      have h4 : (d - c - 1).succ = d - c := nat_sub_add_cancel h3
      change Int.ofNat ((b - a - 1).succ * (d - c - 1).succ) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [h2, h4, hof]
      apply subNatNat_eq_of_add_eq
      have hb : b = (b - a) + a := Eq.symm (nat_sub_add_cancel (nat_le_of_lt haltb))
      have hd : d = (d - c) + c := Eq.symm (nat_sub_add_cancel (nat_le_of_lt hcltd))
      let x := b - a; let y := d - c
      change x * y + (a * d + b * c) = (a * c + b * d) + 0
      rw [hb, hd]
      change x * y + (a * (y + c) + (x + a) * c) = (a * c + (x + a) * (y + c)) + 0
      rw [nat_mul_add, nat_add_mul, nat_add_mul, nat_mul_add, nat_mul_add]
      change x * y + (a * y + a * c + (x * c + a * c)) = a * c + (x * y + x * c + (a * y + a * c))
      rw [nat_add_comm (a * c) (x * y + x * c + (a * y + a * c)),
          nat_add_assoc (x * y) (x * c) (a * y + a * c),
          nat_add_assoc (x * y) (x * c + (a * y + a * c)) (a * c)]
      congr 1
      rw [nat_add_comm (x * c) (a * y + a * c), nat_add_assoc (a * y + a * c) (x * c) (a * c)]

/-! ## Section 3: All `Int` Ring Laws (100% Literal `[]`) -/

theorem zadd_comm (x y : Int) : x + y = y + x := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  rw [subNatNat_add, subNatNat_add, nat_add_comm a c, nat_add_comm b d]

theorem zadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  obtain ⟨e, f, rfl⟩ := int_eq_subNatNat z
  rw [subNatNat_add, subNatNat_add, subNatNat_add, subNatNat_add, nat_add_assoc, nat_add_assoc]

theorem zzero_add (x : Int) : (0 : Int) + x = x := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [h0, subNatNat_add, nat_zero_add, nat_zero_add]

theorem zadd_zero (x : Int) : x + (0 : Int) = x := by
  rw [zadd_comm, zzero_add]

theorem zadd_left_neg (x : Int) : -x + x = 0 := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  rw [subNatNat_neg, subNatNat_add]
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [h0]
  apply subNatNat_eq_of_add_eq
  rw [nat_zero_add, nat_add_comm b a]
  rfl

theorem zadd_right_neg (x : Int) : x + -x = 0 := by
  rw [zadd_comm, zadd_left_neg]

theorem zneg_neg (x : Int) : -(-x) = x := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  rw [subNatNat_neg, subNatNat_neg]

theorem zneg_zero : -(0 : Int) = 0 := rfl

theorem zneg_add (x y : Int) : -(x + y) = -x + -y := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  rw [subNatNat_add, subNatNat_neg, subNatNat_neg, subNatNat_neg, subNatNat_add]

theorem zsub_eq_add_neg (a b : Int) : a - b = a + (-b) := rfl

theorem zsub_self (a : Int) : a - a = 0 := zadd_right_neg a

theorem zsub_zero (a : Int) : a - 0 = a := by
  rw [zsub_eq_add_neg, zneg_zero, zadd_zero]

theorem zzero_sub (a : Int) : (0 : Int) - a = -a := by
  rw [zsub_eq_add_neg, zzero_add]

theorem zneg_sub (a b : Int) : -(a - b) = b - a := by
  rw [zsub_eq_add_neg, zneg_add, zneg_neg, zadd_comm, ← zsub_eq_add_neg]

theorem zadd_right_cancel {a b c : Int} (h : a + c = b + c) : a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := congrArg (· + -c) h
  rw [zadd_assoc, zadd_right_neg, zadd_zero, zadd_assoc, zadd_right_neg, zadd_zero] at h1
  exact h1

theorem zadd_left_cancel {a b c : Int} (h : c + a = c + b) : a = b := by
  rw [zadd_comm c a, zadd_comm c b] at h
  exact zadd_right_cancel h

theorem zmul_comm (x y : Int) : x * y = y * x := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  rw [subNatNat_mul, subNatNat_mul,
      nat_mul_comm a c, nat_mul_comm b d, nat_mul_comm a d, nat_mul_comm b c,
      nat_add_comm (d * a) (c * b)]

theorem zmul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  obtain ⟨e, f, rfl⟩ := int_eq_subNatNat z
  rw [subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_mul]
  apply subNatNat_eq_of_add_eq
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  repeat rw [nat_mul_assoc]
  let t1 := a * (c * e); let t2 := b * (d * e); let t3 := a * (d * f); let t4 := b * (c * f)
  let s1 := a * (c * f); let s2 := b * (d * f); let s3 := a * (d * e); let s4 := b * (c * e)
  change ((t1 + t2) + (t3 + t4)) + ((s1 + s3) + (s4 + s2)) =
         ((t1 + t3) + (t4 + t2)) + ((s1 + s2) + (s3 + s4))
  have h4L : (t1 + t2) + (t3 + t4) = (t1 + t3) + (t4 + t2) := by
    rw [nat_add_assoc t1 t2 (t3 + t4), nat_add_comm t2 (t3 + t4),
        nat_add_assoc t3 t4 t2, ← nat_add_assoc t1 t3 (t4 + t2)]
  have h4R : (s1 + s3) + (s4 + s2) = (s1 + s2) + (s3 + s4) := by
    rw [nat_add_assoc s1 s3 (s4 + s2), nat_add_comm s4 s2,
        ← nat_add_assoc s3 s2 s4, nat_add_comm s3 s2,
        nat_add_assoc s2 s3 s4, ← nat_add_assoc s1 s2 (s3 + s4)]
  rw [h4L, h4R]

theorem zone_mul (x : Int) : (1 : Int) * x = x := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  have h1 : (1 : Int) = Int.subNatNat 1 0 := rfl
  rw [h1, subNatNat_mul, nat_one_mul, nat_one_mul]
  change Int.subNatNat (a + 0 * b) (b + 0 * a) = Int.subNatNat a b
  rw [nat_zero_mul, nat_zero_mul]; rfl

theorem zmul_one (x : Int) : x * (1 : Int) = x := by
  rw [zmul_comm, zone_mul]

theorem zzero_mul (x : Int) : (0 : Int) * x = 0 := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  have h0 : (0 : Int) = Int.subNatNat 0 0 := rfl
  rw [h0, subNatNat_mul, nat_zero_mul, nat_zero_mul]

theorem zmul_zero (x : Int) : x * (0 : Int) = 0 := by
  rw [zmul_comm, zzero_mul]

theorem zmul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  obtain ⟨e, f, rfl⟩ := int_eq_subNatNat z
  rw [subNatNat_add, subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_add,
      nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  congr 1
  · rw [nat_add_assoc (a * c), ← nat_add_assoc (a * e) (b * d), nat_add_comm (a * e) (b * d),
        nat_add_assoc (b * d), ← nat_add_assoc (a * c)]
  · rw [nat_add_assoc (a * d), ← nat_add_assoc (a * f) (b * c), nat_add_comm (a * f) (b * c),
        nat_add_assoc (b * c), ← nat_add_assoc (a * d)]

theorem zadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [zmul_comm (x + y) z, zmul_add, zmul_comm z x, zmul_comm z y]

theorem zneg_mul (x y : Int) : (-x) * y = -(x * y) := by
  obtain ⟨a, b, rfl⟩ := int_eq_subNatNat x
  obtain ⟨c, d, rfl⟩ := int_eq_subNatNat y
  rw [subNatNat_neg, subNatNat_mul, subNatNat_mul, subNatNat_neg,
      nat_add_comm (b * c) (a * d), nat_add_comm (b * d) (a * c)]

theorem zmul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [zmul_comm, zneg_mul, zmul_comm]

theorem zneg_mul_neg (x y : Int) : (-x) * (-y) = x * y := by
  rw [zneg_mul, zmul_neg, zneg_neg]

theorem zmul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  change x * (y + -z) = x * y + -(x * z)
  rw [zmul_add, zmul_neg]

theorem zsub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [zmul_comm (x - y) z, zmul_sub, zmul_comm z x, zmul_comm z y]

theorem zofNat_add (m n : Nat) : Int.ofNat (m + n) = Int.ofNat m + Int.ofNat n := rfl
theorem zofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem zofNat_inj {m n : Nat} (h : Int.ofNat m = Int.ofNat n) : m = n :=
  Int.ofNat.inj h

/-! ## Section 4: Literal-`[]` `Int` Order, Sign, Abs, and Floor Division -/

theorem zle_intro {a b : Int} {n : Nat} (h : b - a = Int.ofNat n) : a ≤ b := by
  change Int.NonNeg (b - a)
  rw [h]
  exact Int.NonNeg.mk n

theorem zle_elim {a b : Int} (h : a ≤ b) : ∃ n : Nat, b - a = Int.ofNat n := by
  change Int.NonNeg (b - a) at h
  cases hba : b - a with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc _ => rw [hba] at h; exact nomatch h

theorem zle_refl (a : Int) : a ≤ a :=
  zle_intro (n := 0) (zadd_right_neg a)

theorem zle_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  obtain ⟨n, hn⟩ := zle_elim h1
  obtain ⟨m, hm⟩ := zle_elim h2
  apply zle_intro (n := n + m)
  have hdiff : c - a = (b - a) + (c - b) := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg,
        zadd_comm b (-a), zadd_assoc (-a) b (c + -b),
        ← zadd_assoc b c (-b), zadd_comm b c, zadd_assoc c b (-b),
        zadd_right_neg, zadd_zero, zadd_comm (-a) c]
  rw [hdiff, hn, hm]; rfl

theorem zle_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  obtain ⟨n, hn⟩ := zle_elim h1
  obtain ⟨m, hm⟩ := zle_elim h2
  have hsum : (b - a) + (a - b) = 0 := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zadd_assoc, ← zadd_assoc (-a) a (-b),
        zadd_left_neg, zzero_add, zadd_right_neg]
  rw [hn, hm] at hsum
  have hnm : n + m = 0 := zofNat_inj hsum
  cases n with
  | zero =>
    have hba0 : b - a = 0 := hn
    have h3 : (b - a) + a = 0 + a := congrArg (· + a) hba0
    rw [zsub_eq_add_neg, zadd_assoc, zadd_left_neg, zadd_zero, zzero_add] at h3
    exact Eq.symm h3
  | succ k =>
    rw [nat_succ_add] at hnm
    exact Nat.noConfusion hnm

theorem zle_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  obtain ⟨n, hn⟩ := zle_elim h
  apply zle_intro (n := 1 + n)
  have hdiff : b - a = 1 + (b - (a + 1)) := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zneg_add,
        zadd_comm 1 (b + (-a + -1)), zadd_assoc b (-a + -1) 1,
        zadd_assoc (-a) (-1) 1, zadd_left_neg, zadd_zero]
  rw [hdiff, hn]; rfl

theorem zadd_le_add_right {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c := by
  obtain ⟨n, hn⟩ := zle_elim h
  apply zle_intro (n := n)
  have hdiff : (b + c) - (a + c) = b - a := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zneg_add,
        zadd_assoc b c (-a + -c), ← zadd_assoc c (-a) (-c),
        zadd_comm c (-a), zadd_assoc (-a) c (-c), zadd_right_neg, zadd_zero]
  rw [hdiff, hn]

theorem zadd_le_add_left {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b := by
  rw [zadd_comm c a, zadd_comm c b]
  exact zadd_le_add_right c h

theorem zadd_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  zle_trans (zadd_le_add_right c h1) (zadd_le_add_left b h2)

theorem zadd_lt_add_left {a b : Int} (c : Int) (h : a < b) : c + a < c + b := by
  change (c + a) + 1 ≤ c + b
  rw [zadd_assoc]
  exact zadd_le_add_left c h

theorem zadd_lt_add_right {a b : Int} (c : Int) (h : a < b) : a + c < b + c := by
  rw [zadd_comm a c, zadd_comm b c]
  exact zadd_lt_add_left c h

theorem zlt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  zle_trans (zadd_le_add_right 1 h1) h2

theorem zlt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  zle_trans h1 h2

theorem zlt_trans {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c :=
  zlt_of_lt_of_le h1 (zle_of_lt h2)

theorem zadd_lt_of_le_of_lt {a b c d : Int} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  zlt_of_le_of_lt (zadd_le_add_right c h1) (zadd_lt_add_left b h2)

theorem zadd_lt_of_lt_of_le {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  zlt_of_lt_of_le (zadd_lt_add_right c h1) (zadd_le_add_left b h2)

theorem zlt_irrefl (a : Int) : ¬ (a < a) := by
  intro h
  obtain ⟨n, hn⟩ := zle_elim h
  have hdiff : a - (a + 1) = Int.negSucc 0 := by
    rw [zsub_eq_add_neg, zneg_add, ← zadd_assoc, zadd_right_neg, zzero_add]; rfl
  rw [hdiff] at hn
  exact Int.noConfusion hn

theorem znot_lt_of_ge {a b : Int} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => zlt_irrefl a (zlt_of_lt_of_le hlt h)

theorem zneg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  obtain ⟨n, hn⟩ := zle_elim h
  apply zle_intro (n := n)
  rw [zsub_eq_add_neg, zneg_neg, zadd_comm (-a) b, ← zsub_eq_add_neg, hn]

theorem zneg_lt_neg {a b : Int} (h : a < b) : -b < -a := by
  have h1 := zadd_lt_add_left (-a + -b) h
  have hL : (-a + -b) + a = -b := by
    rw [zadd_comm (-a) (-b), zadd_assoc, zadd_left_neg, zadd_zero]
  have hR : (-a + -b) + b = -a := by
    rw [zadd_assoc, zadd_left_neg, zadd_zero]
  rw [hL, hR] at h1
  exact h1

theorem zsub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  have h1 := zadd_le_add_right (-a) h
  rw [zadd_right_neg] at h1
  exact h1

theorem zle_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  have h1 := zadd_le_add_right a h
  rw [zzero_add, zsub_eq_add_neg, zadd_assoc, zadd_left_neg, zadd_zero] at h1
  exact h1

theorem zsub_pos_of_lt {a b : Int} (h : a < b) : (0 : Int) < b - a := by
  have h1 := zadd_lt_add_left (-a) h
  rw [zadd_left_neg, zadd_comm (-a) b] at h1
  exact h1

theorem zlt_of_sub_pos {a b : Int} (h : (0 : Int) < b - a) : a < b := by
  have h1 := zadd_lt_add_right a h
  rw [zzero_add, zsub_eq_add_neg, zadd_assoc, zadd_left_neg, zadd_zero] at h1
  exact h1

theorem zofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  zle_intro (n := n) (zsub_zero (Int.ofNat n))

theorem zofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  cases n with
  | zero => exact nomatch h
  | succ k =>
    apply zle_intro (n := k)
    have hs : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [zsub_eq_add_neg, zzero_add, hs, zadd_assoc, zadd_right_neg, zadd_zero]

theorem zofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  apply zle_intro (n := n - m)
  have h1 : Int.ofNat n = Int.ofNat (n - m) + Int.ofNat m := by
    rw [← zofNat_add, nat_sub_add_cancel h]
  rw [h1, zsub_eq_add_neg, zadd_assoc, zadd_right_neg, zadd_zero]

theorem zofNat_lt_ofNat {m n : Nat} (h : m < n) : Int.ofNat m < Int.ofNat n :=
  zofNat_le_ofNat h

/-- Type-level constructive ordering decider on `Int`. -/
def zltOrGe (a b : Int) : PSum (a < b) (b ≤ a) :=
  match h : b - a with
  | Int.ofNat 0 =>
    PSum.inr (by
      have hba : b - a = 0 := h
      have heq : b = a := by
        have h1 := congrArg (· + a) hba
        rw [zsub_eq_add_neg, zadd_assoc, zadd_left_neg, zadd_zero, zzero_add] at h1
        exact h1
      rw [heq]; exact zle_refl a)
  | Int.ofNat (k + 1) =>
    PSum.inl (by
      apply zlt_of_sub_pos
      rw [h]
      exact zofNat_pos (Nat.zero_lt_succ k))
  | Int.negSucc k =>
    PSum.inr (by
      apply zle_intro (n := k + 1)
      have hns : -(b - a) = Int.ofNat (k + 1) := by rw [h]; rfl
      rw [← zneg_sub, hns])

theorem zlt_or_ge (a b : Int) : a < b ∨ b ≤ a :=
  match zltOrGe a b with
  | PSum.inl h => Or.inl h
  | PSum.inr h => Or.inr h

/-- Type-level constructive equality decider on `Int`. -/
def zeqDec (a b : Int) : PSum (a = b) (a ≠ b) :=
  match zltOrGe a b with
  | PSum.inl hlt => PSum.inr (fun heq => by rw [heq] at hlt; exact zlt_irrefl b hlt)
  | PSum.inr hge =>
    match zltOrGe b a with
    | PSum.inl hlt2 => PSum.inr (fun heq => by rw [heq] at hlt2; exact zlt_irrefl b hlt2)
    | PSum.inr hle => PSum.inl (zle_antisymm hle hge)

theorem zmul_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a * b := by
  obtain ⟨m, hm⟩ := zle_elim ha
  obtain ⟨n, hn⟩ := zle_elim hb
  rw [zsub_zero] at hm hn
  apply zle_intro (n := m * n)
  rw [zsub_zero, hm, hn]; rfl

theorem zmul_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) : (0 : Int) < a * b := by
  obtain ⟨m, hm⟩ := zle_elim ha
  obtain ⟨n, hn⟩ := zle_elim hb
  have hm' : a = Int.ofNat (1 + m) := by
    have h1 : a = 1 + (a - (0 + 1)) := by
      rw [zsub_eq_add_neg, zzero_add, zadd_comm 1 (a + -1), zadd_assoc, zadd_left_neg, zadd_zero]
    rw [h1, hm]; rfl
  have hn' : b = Int.ofNat (1 + n) := by
    have h1 : b = 1 + (b - (0 + 1)) := by
      rw [zsub_eq_add_neg, zzero_add, zadd_comm 1 (b + -1), zadd_assoc, zadd_left_neg, zadd_zero]
    rw [h1, hn]; rfl
  apply zle_intro (n := n + m * (1 + n))
  rw [hm', hn', zsub_eq_add_neg, zzero_add]
  have hprod : (1 + m) * (1 + n) = (n + m * (1 + n)) + 1 := by
    rw [nat_add_mul, nat_one_mul, nat_add_assoc, nat_add_comm 1]
  have hof : Int.ofNat (1 + m) * Int.ofNat (1 + n) = Int.ofNat ((n + m * (1 + n)) + 1) := by
    change Int.ofNat ((1 + m) * (1 + n)) = _; exact congrArg Int.ofNat hprod
  rw [hof]
  have hs : Int.ofNat ((n + m * (1 + n)) + 1) = Int.ofNat (n + m * (1 + n)) + 1 := rfl
  rw [hs, zadd_assoc, zadd_right_neg, zadd_zero]

theorem zmul_le_mul_of_nonneg_left {c a b : Int} (h : a ≤ b) (hc : (0 : Int) ≤ c) :
    c * a ≤ c * b := by
  have hnn : (0 : Int) ≤ c * (b - a) := zmul_nonneg hc (zsub_nonneg_of_le h)
  rw [zmul_sub] at hnn
  exact zle_of_sub_nonneg hnn

theorem zmul_le_mul_of_nonneg_right {c a b : Int} (h : a ≤ b) (hc : (0 : Int) ≤ c) :
    a * c ≤ b * c := by
  rw [zmul_comm a c, zmul_comm b c]
  exact zmul_le_mul_of_nonneg_left h hc

theorem zmul_lt_mul_of_pos_right {c a b : Int} (h : a < b) (hc : (0 : Int) < c) :
    a * c < b * c := by
  have hpos : (0 : Int) < (b - a) * c := zmul_pos (zsub_pos_of_lt h) hc
  rw [zsub_mul] at hpos
  exact zlt_of_sub_pos hpos

theorem zmul_lt_mul_of_pos_left {c a b : Int} (h : a < b) (hc : (0 : Int) < c) :
    c * a < c * b := by
  rw [zmul_comm c a, zmul_comm c b]
  exact zmul_lt_mul_of_pos_right h hc

theorem zle_of_mul_le_mul_right {a b c : Int} (hc : (0 : Int) < c) (h : a * c ≤ b * c) : a ≤ b := by
  cases zltOrGe b a with
  | inr hle => exact hle
  | inl hlt =>
    exact False.elim (znot_lt_of_ge h (zmul_lt_mul_of_pos_right hlt hc))

theorem zlt_of_mul_lt_mul_right {a b c : Int} (hc : (0 : Int) < c) (h : a * c < b * c) : a < b := by
  cases zltOrGe a b with
  | inl hlt => exact hlt
  | inr hge =>
    exact False.elim (znot_lt_of_ge (zmul_le_mul_of_nonneg_right hge (zle_of_lt hc)) h)

theorem zeq_of_mul_eq_mul_right {a b c : Int} (hc : (0 : Int) < c) (h : a * c = b * c) : a = b :=
  zle_antisymm
    (zle_of_mul_le_mul_right hc (by rw [h]; exact zle_refl _))
    (zle_of_mul_le_mul_right hc (by rw [h]; exact zle_refl _))

theorem zsq_nonneg (a : Int) : (0 : Int) ≤ a * a := by
  cases zltOrGe a 0 with
  | inr hge => exact zmul_nonneg hge hge
  | inl hlt =>
    have hneg : (0 : Int) ≤ -a := zle_of_lt (by have h1 := zneg_lt_neg hlt; rw [zneg_zero] at h1; exact h1)
    rw [← zneg_mul_neg]
    exact zmul_nonneg hneg hneg

theorem zsq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : (0 : Int) < a * a := by
  cases zltOrGe a 0 with
  | inl hlt =>
    have hneg : (0 : Int) < -a := by have h1 := zneg_lt_neg hlt; rw [zneg_zero] at h1; exact h1
    rw [← zneg_mul_neg]
    exact zmul_pos hneg hneg
  | inr hge =>
    cases zltOrGe 0 a with
    | inl hpos => exact zmul_pos hpos hpos
    | inr hle => exact False.elim (ha (zle_antisymm hle hge))

theorem zmul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases zeqDec a 0 with
  | inl ha0 => exact Or.inl ha0
  | inr hane =>
    cases zeqDec b 0 with
    | inl hb0 => exact Or.inr hb0
    | inr hbne =>
      have hsq : (0 : Int) < (a * b) * (a * b) := by
        have h1 : (a * b) * (a * b) = (a * a) * (b * b) := by
          rw [zmul_assoc, ← zmul_assoc b a b, zmul_comm b a, zmul_assoc a b b, ← zmul_assoc]
        rw [h1]
        exact zmul_pos (zsq_pos_of_ne_zero hane) (zsq_pos_of_ne_zero hbne)
      rw [h, zmul_zero] at hsq
      exact False.elim (zlt_irrefl 0 hsq)

/-- Constructive integer absolute value. -/
def zabs (a : Int) : Int :=
  match zltOrGe a 0 with
  | PSum.inl _ => -a
  | PSum.inr _ => a

theorem zabs_nonneg (a : Int) : (0 : Int) ≤ zabs a := by
  unfold zabs
  cases zltOrGe a 0 with
  | inl hlt =>
    have h1 := zneg_lt_neg hlt
    rw [zneg_zero] at h1
    exact zle_of_lt h1
  | inr hge => exact hge

theorem zabs_of_nonneg {a : Int} (h : (0 : Int) ≤ a) : zabs a = a := by
  unfold zabs
  cases hcmp : zltOrGe a 0 with
  | inl hlt => exact False.elim (znot_lt_of_ge h hlt)
  | inr _ => rfl

theorem zabs_of_nonpos {a : Int} (h : a ≤ 0) : zabs a = -a := by
  unfold zabs
  cases hcmp : zltOrGe a 0 with
  | inl _ => rfl
  | inr hge =>
    change a = -a
    have h0 : a = 0 := zle_antisymm h hge
    rw [h0]; rfl

theorem zabs_neg (a : Int) : zabs (-a) = zabs a := by
  cases zltOrGe a 0 with
  | inl hlt =>
    have hpos : (0 : Int) ≤ -a := zle_of_lt (by have h1 := zneg_lt_neg hlt; rw [zneg_zero] at h1; exact h1)
    rw [zabs_of_nonneg hpos, zabs_of_nonpos (zle_of_lt hlt)]
  | inr hge =>
    have hnp : -a ≤ 0 := by have h1 := zneg_le_neg hge; rw [zneg_zero] at h1; exact h1
    rw [zabs_of_nonpos hnp, zneg_neg, zabs_of_nonneg hge]

theorem zle_zabs (a : Int) : a ≤ zabs a := by
  cases zltOrGe a 0 with
  | inl hlt =>
    rw [zabs_of_nonpos (zle_of_lt hlt)]
    exact zle_trans (zle_of_lt hlt) (zabs_nonneg a |> fun _ =>
      zle_of_lt (by have h1 := zneg_lt_neg hlt; rw [zneg_zero] at h1; exact h1))
  | inr hge =>
    rw [zabs_of_nonneg hge]
    exact zle_refl a

theorem zneg_zabs_le (a : Int) : -(zabs a) ≤ a := by
  have h1 := zle_zabs (-a)
  rw [zabs_neg] at h1
  have h2 := zneg_le_neg h1
  rw [zneg_neg] at h2
  exact h2

theorem zabs_le_of_bounds {a b : Int} (h1 : -b ≤ a) (h2 : a ≤ b) : zabs a ≤ b := by
  cases zltOrGe a 0 with
  | inl hlt =>
    rw [zabs_of_nonpos (zle_of_lt hlt)]
    have h3 := zneg_le_neg h1
    rw [zneg_neg] at h3
    exact h3
  | inr hge =>
    rw [zabs_of_nonneg hge]
    exact h2

theorem zabs_add_le (a b : Int) : zabs (a + b) ≤ zabs a + zabs b := by
  apply zabs_le_of_bounds
  · rw [zneg_add]
    exact zadd_le_add (zneg_zabs_le a) (zneg_zabs_le b)
  · exact zadd_le_add (zle_zabs a) (zle_zabs b)

theorem zabs_mul (a b : Int) : zabs (a * b) = zabs a * zabs b := by
  cases zltOrGe a 0 with
  | inr ha =>
    cases zltOrGe b 0 with
    | inr hb =>
      rw [zabs_of_nonneg ha, zabs_of_nonneg hb, zabs_of_nonneg (zmul_nonneg ha hb)]
    | inl hb =>
      have hnb : (0 : Int) ≤ -b := zle_of_lt (by have h1 := zneg_lt_neg hb; rw [zneg_zero] at h1; exact h1)
      have hab : a * b ≤ 0 := by
        have h1 := zmul_nonneg ha hnb
        rw [zmul_neg] at h1
        have h2 := zneg_le_neg h1
        rw [zneg_neg, zneg_zero] at h2
        exact h2
      rw [zabs_of_nonneg ha, zabs_of_nonpos (zle_of_lt hb), zabs_of_nonpos hab, zmul_neg]
  | inl ha =>
    have hna : (0 : Int) ≤ -a := zle_of_lt (by have h1 := zneg_lt_neg ha; rw [zneg_zero] at h1; exact h1)
    cases zltOrGe b 0 with
    | inr hb =>
      have hab : a * b ≤ 0 := by
        have h1 := zmul_nonneg hna hb
        rw [zneg_mul] at h1
        have h2 := zneg_le_neg h1
        rw [zneg_neg, zneg_zero] at h2
        exact h2
      rw [zabs_of_nonpos (zle_of_lt ha), zabs_of_nonneg hb, zabs_of_nonpos hab, zneg_mul]
    | inl hb =>
      have hnb : (0 : Int) ≤ -b := zle_of_lt (by have h1 := zneg_lt_neg hb; rw [zneg_zero] at h1; exact h1)
      have hab : (0 : Int) ≤ a * b := by
        rw [← zneg_mul_neg]; exact zmul_nonneg hna hnb
      rw [zabs_of_nonpos (zle_of_lt ha), zabs_of_nonpos (zle_of_lt hb),
          zabs_of_nonneg hab, zneg_mul_neg]

/-- Constructive floor division of `a : Int` by `d : Nat` (`d > 0`):
    returns `q : Int` satisfying `q * d ≤ a < (q + 1) * d`. -/
def zfloorDiv (a : Int) (d : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (natDivMod n d).1
  | Int.negSucc k => -(Int.ofNat ((natDivMod k d).1 + 1))

theorem zfloorDiv_spec (a : Int) (d : Nat) (hd : 0 < d) :
    zfloorDiv a d * Int.ofNat d ≤ a ∧ a < (zfloorDiv a d + 1) * Int.ofNat d := by
  cases a with
  | ofNat n =>
    unfold zfloorDiv
    have hdm := natDivMod_spec n d hd
    let q := (natDivMod n d).1
    let r := (natDivMod n d).2
    have h1 : Int.ofNat q * Int.ofNat d ≤ Int.ofNat n := by
      rw [← zofNat_mul, ← hdm.1]
      exact zofNat_le_ofNat (Nat.le_add_right (q * d) r)
    have h2 : Int.ofNat n < (Int.ofNat q + 1) * Int.ofNat d := by
      have hadd : Int.ofNat q + 1 = Int.ofNat (q + 1) := rfl
      rw [hadd, ← zofNat_mul, ← hdm.1, nat_add_mul, nat_one_mul]
      exact zofNat_lt_ofNat (nat_add_le_add_left (q * d) hdm.2)
    exact ⟨h1, h2⟩
  | negSucc k =>
    dsimp only [zfloorDiv]
    have hdm := natDivMod_spec k d hd
    let q := (natDivMod k d).1
    let r := (natDivMod k d).2
    have hns : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hns]
    constructor
    · -- `-(q + 1) * d ≤ -(k + 1)` iff `k + 1 ≤ (q + 1) * d`
      change -(Int.ofNat (q + 1)) * Int.ofNat d ≤ -(Int.ofNat (k + 1))
      rw [zneg_mul, ← zofNat_mul]
      apply zneg_le_neg
      apply zofNat_le_ofNat
      rw [← hdm.1, nat_add_mul, nat_one_mul, nat_add_assoc]
      exact nat_add_le_add_left (q * d) hdm.2
    · -- `-(k + 1) < (-(q + 1) + 1) * d = -q * d` iff `q * d < k + 1`
      change -(Int.ofNat (k + 1)) < (-(Int.ofNat (q + 1)) + 1) * Int.ofNat d
      have hq : -(Int.ofNat (q + 1)) + 1 = -(Int.ofNat q) := by
        have h1 : Int.ofNat (q + 1) = Int.ofNat q + 1 := rfl
        rw [h1, zneg_add, zadd_assoc, zadd_left_neg, zadd_zero]
      rw [hq, zneg_mul, ← zofNat_mul]
      apply zneg_lt_neg
      apply zofNat_lt_ofNat
      rw [← hdm.1]
      exact Nat.lt_succ_of_le (Nat.le_add_right (q * d) r)

end IntCore
end AtomicRat
