-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ZeroAxiomInt.lean
  100% Axiom-Free (`0` Classical.choice, `0` propext, `0` Quot.sound, `0` sorryAx)
  constructive ring, order, and finite-sum library directly on Lean 4's native `Int` and `Nat`.
  Uses the Grothendieck pair embedding `toPair : Int → Nat × Nat` (without quotients!)
  so every `Int` ring and order law reduces in 2-5 lines to pure `Nat` arithmetic.
-/

namespace HoffmanDelsarte

/-! ### Part 1: Pure Zero-Axiom `Nat` Helpers (all proved by direct induction) -/

theorem n_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * b * k + a * b = a * (b * k + b)
    rw [ih, Nat.left_distrib]

theorem n_lt_irrefl (n : Nat) (h : n < n) : False := by
  induction n with
  | zero => exact Nat.not_succ_le_zero 0 h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem n_lt_or_eq_of_le {a b : Nat} (h : a ≤ b) : a < b ∨ a = b := by
  cases h with
  | refl => exact Or.inr rfl
  | step h' => exact Or.inl (Nat.succ_le_succ h')

theorem n_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem n_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c :=
  n_add_right_cancel ((Nat.add_comm b a).trans (h.trans (Nat.add_comm a c)))

theorem n_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm (a + b) c).trans ((Nat.left_distrib c a b).trans
    (congr (congrArg HAdd.hAdd (Nat.mul_comm c a)) (Nat.mul_comm c b)))

theorem n_zero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

theorem n_succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

theorem n_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero k h)
    | succ a' =>
      have h' : k ≤ a' := Nat.le_of_succ_le_succ h
      rw [n_succ_sub_succ]
      exact (Nat.add_assoc (a' - k) k 1).symm.trans (congrArg Nat.succ (ih h'))

theorem n_lt_of_sub_eq_succ {a b k : Nat} (h : b - a = k + 1) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.noConfusion h)
    | succ b' => exact Nat.succ_le_succ (Nat.zero_le b')
  | succ a' ih =>
    cases b with
    | zero =>
      rw [n_zero_sub] at h
      exact False.elim (Nat.noConfusion h)
    | succ b' =>
      rw [n_succ_sub_succ] at h
      exact Nat.succ_le_succ (ih h)

theorem n_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) :=
  Eq.trans (Eq.symm (Nat.add_assoc a b c))
    (Eq.trans (congrArg (· + c) (Nat.add_comm a b)) (Nat.add_assoc b a c))

theorem n_add_add_add_comm (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  Eq.trans (Nat.add_assoc a b (c + d))
    (Eq.trans (congrArg (a + ·) (n_add_left_comm b c d))
      (Eq.symm (Nat.add_assoc a c (b + d))))

theorem n_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inr (Nat.le_refl 0)
    | succ b' => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b'))
  | succ a' ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (a' + 1))
    | succ b' =>
      cases ih b' with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem n_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem n_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact n_le_of_add_le_add_right h

theorem n_mul_pos_cancel_left {c a b : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases n_lt_or_ge b a with
  | inr hle => exact hle
  | inl hba =>
    have h1 : c * (b + 1) ≤ c * a := Nat.mul_le_mul_left c hba
    have h4 : c * (b + 1) = c * b + c :=
      (Nat.left_distrib c b 1).trans (congrArg (c * b + ·) (Nat.mul_one c))
    have h2 : c * b + c ≤ c * b + 0 := Nat.le_trans (h4 ▸ h1) h
    have h6 : c ≤ 0 := n_le_of_add_le_add_left h2
    exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hc h6))

/-- Zero-axiom floor bound: if `q * m ≤ p` and `p < q * (B + 1)`, then `m ≤ B`! -/
theorem n_le_of_mul_le_lt {q m p B : Nat} (h : q * m ≤ p) (hlt : p < q * (B + 1)) : m ≤ B := by
  cases n_lt_or_ge B m with
  | inr hle => exact hle
  | inl hBm =>
    have h1 : q * (B + 1) ≤ q * m := Nat.mul_le_mul_left q hBm
    have h2 : q * (B + 1) ≤ p := Nat.le_trans h1 h
    exact False.elim (Nat.not_le_of_gt hlt h2)

/-! ### Part 2: Grothendieck Pair Embedding for Zero-Axiom `Int` Ring & Order -/

def toPair : Int → Nat × Nat
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

def ZRel (p q : Nat × Nat) : Prop := p.1 + q.2 = q.1 + p.2

theorem ZRel_refl (p : Nat × Nat) : ZRel p p := rfl
theorem ZRel_symm {p q : Nat × Nat} (h : ZRel p q) : ZRel q p := Eq.symm h

theorem ZRel_trans {p q r : Nat × Nat} (h1 : ZRel p q) (h2 : ZRel q r) : ZRel p r := by
  have s1 : (p.1 + r.2) + q.2 = (p.1 + q.2) + r.2 :=
    Eq.trans (Nat.add_assoc p.1 r.2 q.2)
      (Eq.trans (congrArg (p.1 + ·) (Nat.add_comm r.2 q.2)) (Eq.symm (Nat.add_assoc p.1 q.2 r.2)))
  have s2 : (p.1 + q.2) + r.2 = (q.1 + p.2) + r.2 := congrArg (· + r.2) h1
  have s3 : (q.1 + p.2) + r.2 = (q.1 + r.2) + p.2 :=
    Eq.trans (Nat.add_assoc q.1 p.2 r.2)
      (Eq.trans (congrArg (q.1 + ·) (Nat.add_comm p.2 r.2)) (Eq.symm (Nat.add_assoc q.1 r.2 p.2)))
  have s4 : (q.1 + r.2) + p.2 = (r.1 + q.2) + p.2 := congrArg (· + p.2) h2
  have s5 : (r.1 + q.2) + p.2 = (r.1 + p.2) + q.2 :=
    Eq.trans (Nat.add_assoc r.1 q.2 p.2)
      (Eq.trans (congrArg (r.1 + ·) (Nat.add_comm q.2 p.2)) (Eq.symm (Nat.add_assoc r.1 p.2 q.2)))
  exact n_add_right_cancel (Eq.trans s1 (Eq.trans s2 (Eq.trans s3 (Eq.trans s4 s5))))

theorem ZRel_add {p1 p2 q1 q2 : Nat × Nat} (h1 : ZRel p1 q1) (h2 : ZRel p2 q2) :
    ZRel (p1.1 + p2.1, p1.2 + p2.2) (q1.1 + q2.1, q1.2 + q2.2) := by
  change (p1.1 + p2.1) + (q1.2 + q2.2) = (q1.1 + q2.1) + (p1.2 + p2.2)
  exact Eq.trans (n_add_add_add_comm p1.1 p2.1 q1.2 q2.2)
    (Eq.trans (congrArg (· + (p2.1 + q2.2)) h1)
      (Eq.trans (congrArg ((q1.1 + p1.2) + ·) h2)
        (Eq.symm (n_add_add_add_comm q1.1 q2.1 p1.2 p2.2))))

theorem ZRel_neg {p q : Nat × Nat} (h : ZRel p q) : ZRel (p.2, p.1) (q.2, q.1) := by
  change p.2 + q.1 = q.2 + p.1
  exact Eq.trans (Nat.add_comm p.2 q.1) (Eq.trans (Eq.symm h) (Nat.add_comm p.1 q.2))

def pairMul (p q : Nat × Nat) : Nat × Nat :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem ZRel_mul_left {p1 p2 q : Nat × Nat} (h : ZRel p1 p2) :
    ZRel (pairMul p1 q) (pairMul p2 q) := by
  change (p1.1 * q.1 + p1.2 * q.2) + (p2.1 * q.2 + p2.2 * q.1) =
         (p2.1 * q.1 + p2.2 * q.2) + (p1.1 * q.2 + p1.2 * q.1)
  have e1 : (p1.1 * q.1 + p1.2 * q.2) + (p2.1 * q.2 + p2.2 * q.1) =
            (p1.1 + p2.2) * q.1 + (p1.2 + p2.1) * q.2 := by
    have a := n_add_add_add_comm (p1.1 * q.1) (p1.2 * q.2) (p2.2 * q.1) (p2.1 * q.2)
    have b : (p2.1 * q.2 + p2.2 * q.1) = (p2.2 * q.1 + p2.1 * q.2) := Nat.add_comm _ _
    have c : (p1.1 * q.1 + p2.2 * q.1) + (p1.2 * q.2 + p2.1 * q.2) =
             (p1.1 + p2.2) * q.1 + (p1.2 + p2.1) * q.2 :=
      congrArg (· + (p1.2 * q.2 + p2.1 * q.2)) (Eq.symm (n_right_distrib p1.1 p2.2 q.1))
        |>.trans (congrArg ((p1.1 + p2.2) * q.1 + ·) (Eq.symm (n_right_distrib p1.2 p2.1 q.2)))
    exact (congrArg ((p1.1 * q.1 + p1.2 * q.2) + ·) b).trans (a.trans c)
  have e2 : (p2.1 * q.1 + p2.2 * q.2) + (p1.1 * q.2 + p1.2 * q.1) =
            (p2.1 + p1.2) * q.1 + (p2.2 + p1.1) * q.2 := by
    have a := n_add_add_add_comm (p2.1 * q.1) (p2.2 * q.2) (p1.2 * q.1) (p1.1 * q.2)
    have b : (p1.1 * q.2 + p1.2 * q.1) = (p1.2 * q.1 + p1.1 * q.2) := Nat.add_comm _ _
    have c : (p2.1 * q.1 + p1.2 * q.1) + (p2.2 * q.2 + p1.1 * q.2) =
             (p2.1 + p1.2) * q.1 + (p2.2 + p1.1) * q.2 :=
      congrArg (· + (p2.2 * q.2 + p1.1 * q.2)) (Eq.symm (n_right_distrib p2.1 p1.2 q.1))
        |>.trans (congrArg ((p2.1 + p1.2) * q.1 + ·) (Eq.symm (n_right_distrib p2.2 p1.1 q.2)))
    exact (congrArg ((p2.1 * q.1 + p2.2 * q.2) + ·) b).trans (a.trans c)
  have h' : p1.2 + p2.1 = p2.2 + p1.1 :=
    (Nat.add_comm p1.2 p2.1).trans ((Eq.symm h).trans (Nat.add_comm p1.1 p2.2))
  exact e1.trans (Eq.trans (congrArg (· * q.1 + (p1.2 + p2.1) * q.2) h)
    (Eq.trans (congrArg ((p2.1 + p1.2) * q.1 + · * q.2) h') (Eq.symm e2)))

theorem pairMul_comm (p q : Nat × Nat) : pairMul p q = pairMul q p := by
  change (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1) =
         (q.1 * p.1 + q.2 * p.2, q.1 * p.2 + q.2 * p.1)
  have h1 : p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2 :=
    (congrArg (· + p.2 * q.2) (Nat.mul_comm p.1 q.1)).trans
      (congrArg (q.1 * p.1 + ·) (Nat.mul_comm p.2 q.2))
  have h2 : p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1 :=
    (Nat.add_comm (p.1 * q.2) (p.2 * q.1)).trans
      ((congrArg (· + p.1 * q.2) (Nat.mul_comm p.2 q.1)).trans
        (congrArg (q.1 * p.2 + ·) (Nat.mul_comm p.1 q.2)))
  exact congr (congrArg Prod.mk h1) h2

theorem ZRel_mul_right {p q1 q2 : Nat × Nat} (h : ZRel q1 q2) :
    ZRel (pairMul p q1) (pairMul p q2) := by
  have h1 := ZRel_mul_left (q := p) h
  rw [pairMul_comm q1 p, pairMul_comm q2 p] at h1
  exact h1

theorem toPair_inj {a b : Int} (h : ZRel (toPair a) (toPair b)) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change m + 0 = n + 0 at h
      exact congrArg Int.ofNat h
    | negSucc n =>
      change m + (n + 1) = 0 + 0 at h
      exact False.elim (Nat.noConfusion (Eq.symm h))
  | negSucc m =>
    cases b with
    | ofNat n =>
      change 0 + 0 = n + (m + 1) at h
      exact False.elim (Nat.noConfusion h)
    | negSucc n =>
      change 0 + (n + 1) = 0 + (m + 1) at h
      have h' : n + 1 = m + 1 := n_add_left_cancel h
      exact congrArg Int.negSucc (Eq.symm (Nat.succ.inj h'))

theorem toPair_subNatNat (m n : Nat) : ZRel (toPair (Int.subNatNat m n)) (m, n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    change (m - n) + n = m + 0
    exact n_sub_add_cancel hle
  | succ k =>
    have hlt : m < n := n_lt_of_sub_eq_succ h
    have hle : m ≤ n := Nat.le_of_lt hlt
    change 0 + n = m + (k + 1)
    have hs : m + (n - m) = n := Eq.trans (Nat.add_comm m (n - m)) (n_sub_add_cancel hle)
    exact Eq.trans (Nat.zero_add n) (Eq.trans (Eq.symm hs) (congrArg (m + ·) h))

theorem toPair_add (a b : Int) :
    ZRel (toPair (a + b)) ((toPair a).1 + (toPair b).1, (toPair a).2 + (toPair b).2) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      have h := toPair_subNatNat m (n + 1)
      change ZRel (toPair (Int.subNatNat m (Nat.succ n))) (m + 0, 0 + (n + 1))
      have hz : 0 + (n + 1) = n + 1 := Nat.zero_add (n + 1)
      exact hz.symm ▸ h
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h := toPair_subNatNat n (m + 1)
      change ZRel (toPair (Int.subNatNat n (Nat.succ m))) (0 + n, (m + 1) + 0)
      have hn : 0 + n = n := Nat.zero_add n
      exact hn.symm ▸ h
    | negSucc n =>
      change 0 + ((m + 1) + (n + 1)) = 0 + (m + n + 1 + 1)
      have h1 : (m + 1) + (n + 1) = m + n + 1 + 1 :=
        Eq.trans (Nat.add_assoc (m + 1) n 1)
          (congrArg (· + 1) (Eq.trans (Nat.add_assoc m 1 n)
            (Eq.trans (congrArg (m + ·) (Nat.add_comm 1 n)) (Eq.symm (Nat.add_assoc m n 1)))))
      exact congrArg (0 + ·) h1

theorem toPair_neg (a : Int) : ZRel (toPair (-a)) ((toPair a).2, (toPair a).1) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m' => rfl
  | negSucc m => rfl

theorem toPair_sub (a b : Int) :
    ZRel (toPair (a - b)) ((toPair a).1 + (toPair b).2, (toPair a).2 + (toPair b).1) :=
  ZRel_trans (toPair_add a (-b)) (ZRel_add (ZRel_refl _) (toPair_neg b))

theorem toPair_negOfNat (n : Nat) : ZRel (toPair (Int.negOfNat n)) (0, n) := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem toPair_mul (a b : Int) : ZRel (toPair (a * b)) (pairMul (toPair a) (toPair b)) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change m * n + (m * 0 + 0 * n) = (m * n + 0 * 0) + 0
      have h1 : m * 0 + 0 * n = 0 := congrArg (0 + ·) (Nat.zero_mul n)
      exact h1.symm ▸ rfl
    | negSucc n =>
      have h := toPair_negOfNat (m * (n + 1))
      change ZRel (toPair (Int.negOfNat (m * Nat.succ n)))
        (m * 0 + 0 * (n + 1), m * (n + 1) + 0 * 0)
      have hz : m * 0 + 0 * (n + 1) = 0 := congrArg (0 + ·) (Nat.zero_mul (n + 1))
      exact hz.symm ▸ h
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h := toPair_negOfNat ((m + 1) * n)
      change ZRel (toPair (Int.negOfNat (Nat.succ m * n)))
        (0 * n + (m + 1) * 0, 0 * 0 + (m + 1) * n)
      have hz1 : 0 * n + (m + 1) * 0 = 0 := congrArg (· + 0) (Nat.zero_mul n)
      have hz2 : 0 * 0 + (m + 1) * n = (m + 1) * n := Nat.zero_add _
      exact hz1.symm ▸ hz2.symm ▸ h
    | negSucc n =>
      change (m + 1) * (n + 1) + (0 * (n + 1) + (m + 1) * 0) =
             (0 * 0 + (m + 1) * (n + 1)) + 0
      have hz1 : 0 * (n + 1) + (m + 1) * 0 = 0 := congrArg (· + 0) (Nat.zero_mul (n + 1))
      have hz2 : 0 * 0 + (m + 1) * (n + 1) = (m + 1) * (n + 1) := Nat.zero_add _
      exact hz1.symm ▸ hz2.symm ▸ rfl

/-! ### Part 3: Zero-Axiom Commutative Ring Laws on `Int` -/

theorem z_add_comm (a b : Int) : a + b = b + a := by
  apply toPair_inj
  refine ZRel_trans (toPair_add a b) (ZRel_trans ?_ (ZRel_symm (toPair_add b a)))
  change ((toPair a).1 + (toPair b).1) + ((toPair b).2 + (toPair a).2) =
         ((toPair b).1 + (toPair a).1) + ((toPair a).2 + (toPair b).2)
  exact congr (congrArg HAdd.hAdd (Nat.add_comm _ _)) (Nat.add_comm _ _)

theorem z_add_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  apply toPair_inj
  have hL := ZRel_trans (toPair_add (a + b) c) (ZRel_add (toPair_add a b) (ZRel_refl _))
  have hR := ZRel_trans (toPair_add a (b + c)) (ZRel_add (ZRel_refl _) (toPair_add b c))
  refine ZRel_trans hL (ZRel_trans ?_ (ZRel_symm hR))
  have e1 := Nat.add_assoc (toPair a).1 (toPair b).1 (toPair c).1
  have e2 := Nat.add_assoc (toPair a).2 (toPair b).2 (toPair c).2
  change ((toPair a).1 + (toPair b).1 + (toPair c).1) + ((toPair a).2 + ((toPair b).2 + (toPair c).2)) =
         ((toPair a).1 + ((toPair b).1 + (toPair c).1)) + ((toPair a).2 + (toPair b).2 + (toPair c).2)
  exact congr (congrArg HAdd.hAdd e1) (Eq.symm e2)

theorem z_add_zero (a : Int) : a + 0 = a := by
  apply toPair_inj
  exact toPair_add a 0

theorem z_zero_add (a : Int) : 0 + a = a :=
  Eq.trans (z_add_comm 0 a) (z_add_zero a)

theorem z_add_neg (a : Int) : a + (-a) = 0 := by
  apply toPair_inj
  refine ZRel_trans (toPair_add a (-a)) (ZRel_trans (ZRel_add (ZRel_refl _) (toPair_neg a)) ?_)
  change ((toPair a).1 + (toPair a).2) + 0 = 0 + ((toPair a).2 + (toPair a).1)
  exact (Nat.add_comm (toPair a).1 (toPair a).2).trans (Nat.zero_add ((toPair a).2 + (toPair a).1)).symm

theorem z_neg_add (a : Int) : (-a) + a = 0 :=
  Eq.trans (z_add_comm (-a) a) (z_add_neg a)

theorem z_sub_eq (a b : Int) : a - b = a + (-b) := rfl
theorem z_sub_self (a : Int) : a - a = 0 := z_add_neg a

theorem z_neg_neg (a : Int) : -(-a) = a := by
  apply toPair_inj
  exact ZRel_trans (toPair_neg (-a)) (ZRel_neg (toPair_neg a))

theorem z_neg_add_distrib (a b : Int) : -(a + b) = (-a) + (-b) := by
  apply toPair_inj
  have hL := ZRel_trans (toPair_neg (a + b)) (ZRel_neg (toPair_add a b))
  have hR := ZRel_trans (toPair_add (-a) (-b)) (ZRel_add (toPair_neg a) (toPair_neg b))
  exact ZRel_trans hL (ZRel_symm hR)

theorem z_mul_comm (a b : Int) : a * b = b * a := by
  apply toPair_inj
  refine ZRel_trans (toPair_mul a b) (ZRel_trans ?_ (ZRel_symm (toPair_mul b a)))
  rw [pairMul_comm]
  exact ZRel_refl _

theorem z_mul_one (a : Int) : a * 1 = a := by
  apply toPair_inj
  refine ZRel_trans (toPair_mul a 1) ?_
  change ((toPair a).1 * 1 + (toPair a).2 * 0) + (toPair a).2 =
         (toPair a).1 + ((toPair a).1 * 0 + (toPair a).2 * 1)
  have h1 : (toPair a).1 * 1 + (toPair a).2 * 0 = (toPair a).1 := Nat.mul_one _
  have h2 : (toPair a).1 * 0 + (toPair a).2 * 1 = (toPair a).2 :=
    (Nat.zero_add _).trans (Nat.mul_one _)
  exact congr (congrArg HAdd.hAdd h1) (Eq.symm h2)

theorem z_one_mul (a : Int) : 1 * a = a :=
  Eq.trans (z_mul_comm 1 a) (z_mul_one a)

theorem z_mul_zero (a : Int) : a * 0 = 0 := by
  apply toPair_inj
  exact toPair_mul a 0

theorem z_zero_mul (a : Int) : 0 * a = 0 :=
  Eq.trans (z_mul_comm 0 a) (z_mul_zero a)

theorem z_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  apply toPair_inj
  have hL := ZRel_trans (toPair_mul a (b + c)) (ZRel_mul_right (toPair_add b c))
  have hR := ZRel_trans (toPair_add (a * b) (a * c)) (ZRel_add (toPair_mul a b) (toPair_mul a c))
  refine ZRel_trans hL (ZRel_trans ?_ (ZRel_symm hR))
  let p := toPair a; let q := toPair b; let r := toPair c
  have e1 : p.1 * (q.1 + r.1) + p.2 * (q.2 + r.2) =
            (p.1 * q.1 + p.2 * q.2) + (p.1 * r.1 + p.2 * r.2) :=
    (congr (congrArg HAdd.hAdd (Nat.left_distrib p.1 q.1 r.1)) (Nat.left_distrib p.2 q.2 r.2)).trans
      (n_add_add_add_comm _ _ _ _)
  have e2 : p.1 * (q.2 + r.2) + p.2 * (q.1 + r.1) =
            (p.1 * q.2 + p.2 * q.1) + (p.1 * r.2 + p.2 * r.1) :=
    (congr (congrArg HAdd.hAdd (Nat.left_distrib p.1 q.2 r.2)) (Nat.left_distrib p.2 q.1 r.1)).trans
      (n_add_add_add_comm _ _ _ _)
  change (p.1 * (q.1 + r.1) + p.2 * (q.2 + r.2)) + ((p.1 * q.2 + p.2 * q.1) + (p.1 * r.2 + p.2 * r.1)) =
         ((p.1 * q.1 + p.2 * q.2) + (p.1 * r.1 + p.2 * r.2)) + (p.1 * (q.2 + r.2) + p.2 * (q.1 + r.1))
  exact congr (congrArg HAdd.hAdd e1) (Eq.symm e2)

theorem z_add_mul (a b c : Int) : (a + b) * c = a * c + b * c :=
  (z_mul_comm (a + b) c).trans ((z_mul_add c a b).trans
    (congr (congrArg HAdd.hAdd (z_mul_comm c a)) (z_mul_comm c b)))

theorem z_mul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  apply toPair_inj
  have hL := ZRel_trans (toPair_mul (a * b) c) (ZRel_mul_left (toPair_mul a b))
  have hR := ZRel_trans (toPair_mul a (b * c)) (ZRel_mul_right (toPair_mul b c))
  refine ZRel_trans hL (ZRel_trans ?_ (ZRel_symm hR))
  let p := toPair a; let q := toPair b; let r := toPair c
  have e1 : (p.1 * q.1 + p.2 * q.2) * r.1 + (p.1 * q.2 + p.2 * q.1) * r.2 =
            p.1 * (q.1 * r.1 + q.2 * r.2) + p.2 * (q.1 * r.2 + q.2 * r.1) := by
    have s1 := n_right_distrib (p.1 * q.1) (p.2 * q.2) r.1
    have s2 := n_right_distrib (p.1 * q.2) (p.2 * q.1) r.2
    have t1 := Nat.left_distrib p.1 (q.1 * r.1) (q.2 * r.2)
    have t2 := Nat.left_distrib p.2 (q.1 * r.2) (q.2 * r.1)
    rw [s1, s2, t1, t2,
        n_mul_assoc p.1 q.1 r.1, n_mul_assoc p.2 q.2 r.1,
        n_mul_assoc p.1 q.2 r.2, n_mul_assoc p.2 q.1 r.2,
        n_add_add_add_comm, Nat.add_comm (p.2 * (q.2 * r.1)) (p.2 * (q.1 * r.2))]
  have e2 : (p.1 * q.1 + p.2 * q.2) * r.2 + (p.1 * q.2 + p.2 * q.1) * r.1 =
            p.1 * (q.1 * r.2 + q.2 * r.1) + p.2 * (q.1 * r.1 + q.2 * r.2) := by
    have s1 := n_right_distrib (p.1 * q.1) (p.2 * q.2) r.2
    have s2 := n_right_distrib (p.1 * q.2) (p.2 * q.1) r.1
    have t1 := Nat.left_distrib p.1 (q.1 * r.2) (q.2 * r.1)
    have t2 := Nat.left_distrib p.2 (q.1 * r.1) (q.2 * r.2)
    rw [s1, s2, t1, t2,
        n_mul_assoc p.1 q.1 r.2, n_mul_assoc p.2 q.2 r.2,
        n_mul_assoc p.1 q.2 r.1, n_mul_assoc p.2 q.1 r.1,
        n_add_add_add_comm, Nat.add_comm (p.2 * (q.2 * r.2)) (p.2 * (q.1 * r.1))]
  change ((p.1 * q.1 + p.2 * q.2) * r.1 + (p.1 * q.2 + p.2 * q.1) * r.2) +
         (p.1 * (q.1 * r.2 + q.2 * r.1) + p.2 * (q.1 * r.1 + q.2 * r.2)) =
         (p.1 * (q.1 * r.1 + q.2 * r.2) + p.2 * (q.1 * r.2 + q.2 * r.1)) +
         ((p.1 * q.1 + p.2 * q.2) * r.2 + (p.1 * q.2 + p.2 * q.1) * r.1)
  exact congr (congrArg HAdd.hAdd e1) (Eq.symm e2)

theorem z_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  apply toPair_inj
  have hL := ZRel_trans (toPair_mul (-a) b) (ZRel_mul_left (toPair_neg a))
  have hR := ZRel_trans (toPair_neg (a * b)) (ZRel_neg (toPair_mul a b))
  refine ZRel_trans hL (ZRel_trans ?_ (ZRel_symm hR))
  let p := toPair a; let q := toPair b
  change (p.2 * q.1 + p.1 * q.2) + (p.1 * q.1 + p.2 * q.2) =
         (p.1 * q.2 + p.2 * q.1) + (p.2 * q.2 + p.1 * q.1)
  exact congr (congrArg HAdd.hAdd (Nat.add_comm _ _)) (Nat.add_comm _ _)

theorem z_mul_neg (a b : Int) : a * (-b) = -(a * b) :=
  (z_mul_comm a (-b)).trans ((z_neg_mul b a).trans (congrArg Neg.neg (z_mul_comm b a)))

theorem z_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c :=
  (z_mul_add a b (-c)).trans (congrArg (a * b + ·) (z_mul_neg a c))

theorem z_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c :=
  (z_add_mul a (-b) c).trans (congrArg (a * c + ·) (z_neg_mul b c))

theorem z_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) :=
  (z_add_assoc a b c).symm.trans ((congrArg (· + c) (z_add_comm a b)).trans (z_add_assoc b a c))

theorem z_add_add_add_comm (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) :=
  (z_add_assoc a b (c + d)).trans ((congrArg (a + ·) (z_add_left_comm b c d)).trans
    (z_add_assoc a c (b + d)).symm)

theorem z_add_right_cancel {a b c : Int} (h : a + c = b + c) : a = b := by
  have h1 : (a + c) + (-c) = (b + c) + (-c) := congrArg (· + (-c)) h
  rw [z_add_assoc, z_add_assoc, z_add_neg, z_add_zero, z_add_zero] at h1
  exact h1

theorem z_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [z_sub_eq, z_add_assoc, z_neg_add, z_add_zero, z_zero_add] at h1
  exact h1

theorem z_ofNat_add (m n : Nat) : Int.ofNat (m + n) = Int.ofNat m + Int.ofNat n := rfl
theorem z_ofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

/-! ### Part 4: Zero-Axiom Order Laws on `Int` -/

theorem z_nonneg_of_pair {a : Int} (h : (toPair a).2 ≤ (toPair a).1) : Int.NonNeg a := by
  cases a with
  | ofNat m => exact Int.NonNeg.mk m
  | negSucc m =>
    change m + 1 ≤ 0 at h
    exact False.elim (Nat.not_succ_le_zero m h)

theorem z_pair_of_nonneg {a : Int} (h : Int.NonNeg a) : (toPair a).2 ≤ (toPair a).1 := by
  cases h with
  | mk m => exact Nat.zero_le m

theorem z_le_iff_pair (a b : Int) :
    (a ≤ b → (toPair a).1 + (toPair b).2 ≤ (toPair b).1 + (toPair a).2) ∧
    ((toPair a).1 + (toPair b).2 ≤ (toPair b).1 + (toPair a).2 → a ≤ b) := by
  have hs := toPair_sub b a
  constructor
  · intro hle
    have hnn : (toPair (b - a)).2 ≤ (toPair (b - a)).1 := z_pair_of_nonneg hle
    have h1 : (toPair (b - a)).2 + ((toPair a).1 + (toPair b).2) ≤
              (toPair (b - a)).1 + ((toPair b).2 + (toPair a).1) := by
      have hc : (toPair a).1 + (toPair b).2 = (toPair b).2 + (toPair a).1 := Nat.add_comm _ _
      exact hc ▸ Nat.add_le_add_right hnn _
    have h2 : (toPair (b - a)).2 + ((toPair a).1 + (toPair b).2) ≤
              (toPair (b - a)).2 + ((toPair b).1 + (toPair a).2) := by
      rw [hs, Nat.add_comm ((toPair b).1 + (toPair a).2) (toPair (b - a)).2] at h1
      exact h1
    exact n_le_of_add_le_add_left h2
  · intro hpair
    apply z_nonneg_of_pair
    have h1 : (toPair (b - a)).2 + ((toPair a).1 + (toPair b).2) ≤
              (toPair (b - a)).2 + ((toPair b).1 + (toPair a).2) :=
      Nat.add_le_add_left hpair _
    have h2 : (toPair (b - a)).2 + ((toPair b).2 + (toPair a).1) ≤
              (toPair (b - a)).1 + ((toPair b).2 + (toPair a).1) := by
      rw [Nat.add_comm (toPair a).1 (toPair b).2] at h1
      rw [Nat.add_comm (toPair (b - a)).2 ((toPair b).1 + (toPair a).2), ← hs] at h1
      exact h1
    exact n_le_of_add_le_add_right h2

theorem z_le_refl (a : Int) : a ≤ a :=
  (z_le_iff_pair a a).2 (Nat.le_refl _)

theorem z_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have p1 := (z_le_iff_pair a b).1 h1
  have p2 := (z_le_iff_pair b c).1 h2
  apply (z_le_iff_pair a c).2
  have s := Nat.add_le_add p1 p2
  have hL : ((toPair a).1 + (toPair c).2) + ((toPair b).1 + (toPair b).2) =
            ((toPair a).1 + (toPair b).2) + ((toPair b).1 + (toPair c).2) :=
    (congrArg (((toPair a).1 + (toPair c).2) + ·) (Nat.add_comm (toPair b).1 (toPair b).2)).trans
      ((n_add_add_add_comm (toPair a).1 (toPair c).2 (toPair b).2 (toPair b).1).trans
        (congrArg (((toPair a).1 + (toPair b).2) + ·) (Nat.add_comm (toPair c).2 (toPair b).1)))
  have hR : ((toPair b).1 + (toPair a).2) + ((toPair c).1 + (toPair b).2) =
            ((toPair c).1 + (toPair a).2) + ((toPair b).1 + (toPair b).2) :=
    (n_add_add_add_comm (toPair b).1 (toPair a).2 (toPair c).1 (toPair b).2).trans
      ((congrArg (· + ((toPair a).2 + (toPair b).2)) (Nat.add_comm (toPair b).1 (toPair c).1)).trans
        (n_add_add_add_comm (toPair c).1 (toPair b).1 (toPair a).2 (toPair b).2))
  have s' : ((toPair a).1 + (toPair c).2) + ((toPair b).1 + (toPair b).2) ≤
            ((toPair c).1 + (toPair a).2) + ((toPair b).1 + (toPair b).2) := by
    rw [hL, ← hR]
    exact s
  exact n_le_of_add_le_add_right s'

theorem z_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  toPair_inj (Nat.le_antisymm ((z_le_iff_pair a b).1 h1) ((z_le_iff_pair b a).1 h2))

theorem z_nonneg_of_eq_ofNat {x : Int} {m : Nat} (h : x = Int.ofNat m) : Int.NonNeg x :=
  h.symm ▸ Int.NonNeg.mk m

theorem z_exists_ofNat_of_nonneg {x : Int} (h : Int.NonNeg x) : ∃ m : Nat, x = Int.ofNat m := by
  cases h with
  | mk m => exact ⟨m, rfl⟩

theorem z_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have ⟨m, hm⟩ := z_exists_ofNat_of_nonneg h1
  have ⟨n, hn⟩ := z_exists_ofNat_of_nonneg h2
  have heq : (b + d) - (a + c) = Int.ofNat (m + n) := by
    have hsub : (b + d) - (a + c) = (b - a) + (d - c) := by
      rw [z_sub_eq, z_sub_eq, z_sub_eq, z_neg_add_distrib, z_add_add_add_comm]
    rw [hsub, hm, hn]
    rfl
  exact z_nonneg_of_eq_ofNat heq

theorem z_nonneg_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := z_add_le_add ha hb
  rw [z_add_zero] at h
  exact h

theorem z_ofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n - 0)
  exact z_nonneg_of_eq_ofNat (z_add_zero (Int.ofNat n))

theorem z_ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n :=
  (z_le_iff_pair (Int.ofNat m) (Int.ofNat n)).2 h

theorem z_le_of_ofNat_le {m n : Nat} (h : Int.ofNat m ≤ Int.ofNat n) : m ≤ n :=
  (z_le_iff_pair (Int.ofNat m) (Int.ofNat n)).1 h

theorem z_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have ⟨m, hm⟩ := z_exists_ofNat_of_nonneg ha
  have ⟨n, hn⟩ := z_exists_ofNat_of_nonneg hb
  have ha' : a = Int.ofNat m := (z_add_zero a).symm.trans hm
  have hb' : b = Int.ofNat n := (z_add_zero b).symm.trans hn
  rw [ha', hb']
  exact z_ofNat_nonneg (m * n)

theorem z_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat m => exact z_ofNat_nonneg (m * m)
  | negSucc m => exact z_ofNat_nonneg ((m + 1) * (m + 1))

theorem z_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m' =>
      change Int.ofNat ((m' + 1) * (m' + 1)) = Int.ofNat 0 at h
      have hn : (m' + 1) * (m' + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (m' + 1) * (m' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos m')
      exact False.elim (Nat.not_lt_zero 0 (hn ▸ hpos))
  | negSucc m =>
    change Int.ofNat ((m + 1) * (m + 1)) = Int.ofNat 0 at h
    have hn : (m + 1) * (m + 1) = 0 := Int.ofNat.inj h
    have hpos : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    exact False.elim (Nat.not_lt_zero 0 (hn ▸ hpos))

theorem z_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  have hz : (b - a) - 0 = b - a := z_add_zero (b - a)
  rw [hz] at h
  exact h

theorem z_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  change Int.NonNeg ((b - a) - 0)
  have hz : (b - a) - 0 = b - a := z_add_zero (b - a)
  rw [hz]
  exact h

theorem z_mul_pos_cancel_left {c : Nat} (hc : 0 < c) {x : Int} (h : 0 ≤ Int.ofNat c * x) : 0 ≤ x := by
  cases x with
  | ofNat m => exact z_ofNat_nonneg m
  | negSucc m =>
    have h1 : Int.ofNat c * Int.negSucc m = Int.negOfNat (c * (m + 1)) := rfl
    have h2 : Int.NonNeg (Int.ofNat c * Int.negSucc m) := by
      change Int.NonNeg (Int.ofNat c * Int.negSucc m - 0) at h
      have hz : Int.ofNat c * Int.negSucc m - 0 = Int.ofNat c * Int.negSucc m := z_add_zero _
      rw [hz] at h
      exact h
    rw [h1] at h2
    have hpos : 0 < c * (m + 1) := Nat.mul_pos hc (Nat.succ_pos m)
    cases hcm : c * (m + 1) with
    | zero => exact False.elim (Nat.not_lt_zero 0 (hcm ▸ hpos))
    | succ k =>
      rw [hcm] at h2
      cases h2

theorem z_mul_pos_eq_zero_right {c : Nat} (hc : 0 < c) {x : Int} (h : Int.ofNat c * x = 0) : x = 0 := by
  have h1 : 0 ≤ Int.ofNat c * x := h.symm ▸ z_le_refl 0
  have h2 : 0 ≤ Int.ofNat c * (-x) := by
    rw [z_mul_neg, h]
    exact z_le_refl 0
  have hx1 : 0 ≤ x := z_mul_pos_cancel_left hc h1
  have hx2 : 0 ≤ -x := z_mul_pos_cancel_left hc h2
  have hx3 : x ≤ 0 := by
    apply z_le_of_sub_nonneg
    have hz : 0 - x = -x := z_zero_add (-x)
    exact hz.symm ▸ hx2
  exact z_le_antisymm hx3 hx1

def zAbs : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

theorem z_abs_nonneg (a : Int) : 0 ≤ zAbs a := by
  cases a with
  | ofNat n => exact z_ofNat_nonneg n
  | negSucc n => exact z_ofNat_nonneg (n + 1)

theorem z_abs_neg (a : Int) : zAbs (-a) = zAbs a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

/-- Key Diagonal-Dominance Sum-of-Squares inequality:
    for ANY `a x y : Int`, `0 ≤ |a| * x^2 + |a| * y^2 + 2 * a * x * y`. -/
theorem z_dd_pair_nonneg (a x y : Int) :
    0 ≤ zAbs a * (x * x) + zAbs a * (y * y) + (a * (x * y) + a * (x * y)) := by
  cases a with
  | ofNat n =>
    have hsq : 0 ≤ Int.ofNat n * ((x + y) * (x + y)) :=
      z_mul_nonneg (z_ofNat_nonneg n) (z_sq_nonneg (x + y))
    have h1 : (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
      rw [z_add_mul, z_mul_add, z_mul_add, z_mul_comm y x, z_add_add_add_comm,
          z_add_comm (x * y) (y * y), z_add_add_add_comm]
    have heq : Int.ofNat n * ((x + y) * (x + y)) =
        zAbs (Int.ofNat n) * (x * x) + zAbs (Int.ofNat n) * (y * y) +
        (Int.ofNat n * (x * y) + Int.ofNat n * (x * y)) := by
      change Int.ofNat n * ((x + y) * (x + y)) =
        Int.ofNat n * (x * x) + Int.ofNat n * (y * y) +
        (Int.ofNat n * (x * y) + Int.ofNat n * (x * y))
      rw [h1, z_mul_add, z_mul_add, z_mul_add]
    rw [← heq]
    exact hsq
  | negSucc n =>
    have hsq : 0 ≤ Int.ofNat (n + 1) * ((x - y) * (x - y)) :=
      z_mul_nonneg (z_ofNat_nonneg (n + 1)) (z_sq_nonneg (x - y))
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    have h1 : (x - y) * (x - y) = (x * x + y * y) + (-(x * y) + -(x * y)) := by
      rw [z_sub_mul, z_mul_sub, z_mul_sub, z_mul_comm y x, z_sub_eq, z_sub_eq, z_sub_eq,
          z_neg_add_distrib, z_neg_neg, z_add_add_add_comm,
          z_add_comm (-(x * y)) (y * y), z_add_add_add_comm]
    have heq : Int.ofNat (n + 1) * ((x - y) * (x - y)) =
        zAbs (Int.negSucc n) * (x * x) + zAbs (Int.negSucc n) * (y * y) +
        (Int.negSucc n * (x * y) + Int.negSucc n * (x * y)) := by
      change Int.ofNat (n + 1) * ((x - y) * (x - y)) =
        Int.ofNat (n + 1) * (x * x) + Int.ofNat (n + 1) * (y * y) +
        (Int.negSucc n * (x * y) + Int.negSucc n * (x * y))
      rw [h1, z_mul_add, z_mul_add, z_mul_add, z_mul_neg, hneg, z_neg_mul]
    rw [← heq]
    exact hsq

/-! ### Part 5: Pure Zero-Axiom Boolean Comparison `zLeB` & Finite Sums `sumN` -/

def zNonNegB : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def zLeB (a b : Int) : Bool := zNonNegB (b - a)

theorem z_le_of_zLeB {a b : Int} (h : zLeB a b = true) : a ≤ b := by
  unfold zLeB at h
  change Int.NonNeg (b - a)
  cases hd : b - a with
  | ofNat n => exact Int.NonNeg.mk n
  | negSucc n =>
    rw [hd] at h
    exact Bool.noConfusion h

theorem z_eq_of_zEqB {a b : Int} (h : (zLeB a b && zLeB b a) = true) : a = b := by
  cases h1 : zLeB a b with
  | false => rw [h1] at h; exact Bool.noConfusion h
  | true =>
    cases h2 : zLeB b a with
    | false => rw [h1, h2] at h; exact Bool.noConfusion h
    | true => exact z_le_antisymm (z_le_of_zLeB h1) (z_le_of_zLeB h2)

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact (congrArg (· + 0) ih).trans (z_add_zero 0)

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k f + f k = sumN k g + g k
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k (fun i => f i + g i) + (f k + g k) = (sumN k f + f k) + (sumN k g + g k)
    rw [ih, z_add_add_add_comm]

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k (fun i => f i - g i) + (f k - g k) = (sumN k f + f k) - (sumN k g + g k)
    rw [ih, z_sub_eq, z_sub_eq, z_sub_eq, z_neg_add_distrib, z_add_add_add_comm]

theorem sumN_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => exact (z_mul_zero c).symm
  | succ k ih =>
    change sumN k (fun i => c * f i) + c * f k = c * (sumN k f + f k)
    rw [ih, z_mul_add]

theorem sumN_mul_const (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => exact (z_zero_mul c).symm
  | succ k ih =>
    change sumN k (fun i => f i * c) + f k * c = (sumN k f + f k) * c
    rw [ih, z_add_mul]

theorem sumN_const (n : Nat) (c : Int) : sumN n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => exact (z_zero_mul c).symm
  | succ k ih =>
    change sumN k (fun _ => c) + c = Int.ofNat (k + 1) * c
    have h1 : Int.ofNat 1 * c = c := z_one_mul c
    rw [ih, z_ofNat_add, z_add_mul, h1]

theorem sumN_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) = sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumN_zero n).symm
  | succ k ih =>
    change sumN k (fun i => sumN n (fun j => f i j)) + sumN n (fun j => f k j) =
           sumN n (fun j => sumN k (fun i => f i j) + f k j)
    rw [ih, sumN_add]

theorem sumN_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero => exact z_le_refl 0
  | succ k ih =>
    exact z_nonneg_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumN_le_sumN {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact z_le_refl 0
  | succ k ih =>
    exact z_add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumN_sq_nonneg (n : Nat) (f : Nat → Int) : 0 ≤ sumN n (fun i => f i * f i) :=
  sumN_nonneg (fun i _ => z_sq_nonneg (f i))

theorem sumN_nonneg_eq_zero {n : Nat} {f : Nat → Int}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hsum : sumN n f = 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    change sumN k f + f k = 0 at hsum
    have hprev_nn : 0 ≤ sumN k f := sumN_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
    have hlast_nn : 0 ≤ f k := hnn k (Nat.lt_succ_self k)
    have hlast_le : f k ≤ 0 := by
      have h1 : 0 + f k ≤ sumN k f + f k := z_add_le_add hprev_nn (z_le_refl (f k))
      rw [z_zero_add, hsum] at h1
      exact h1
    have hlast_eq : f k = 0 := z_le_antisymm hlast_le hlast_nn
    have hprev_eq : sumN k f = 0 := by
      rw [hlast_eq, z_add_zero] at hsum
      exact hsum
    intro i hi
    cases n_lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih (fun j hj => hnn j (Nat.lt_succ_of_lt hj)) hprev_eq i hlt
    | inr heq => exact heq ▸ hlast_eq

theorem sumN_sq_eq_zero {n : Nat} {f : Nat → Int}
    (hsum : sumN n (fun i => f i * f i) = 0) : ∀ i, i < n → f i = 0 := by
  intro i hi
  exact z_sq_eq_zero (sumN_nonneg_eq_zero (fun j _ => z_sq_nonneg (f j)) hsum i hi)

def delta (i j : Nat) : Int := if Nat.beq i j then 1 else 0

theorem n_beq_refl (i : Nat) : Nat.beq i i = true := by
  induction i with
  | zero => rfl
  | succ k ih => exact ih

theorem delta_self (i : Nat) : delta i i = 1 := by
  unfold delta
  rw [n_beq_refl i]
  rfl

theorem delta_ne {i j : Nat} (hne : i ≠ j) : delta i j = 0 := by
  unfold delta
  cases h : Nat.beq i j with
  | false => rfl
  | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))

theorem delta_symm (i j : Nat) : delta i j = delta j i := by
  cases h : Nat.beq i j with
  | true =>
    have heq := Nat.eq_of_beq_eq_true h
    rw [heq]
  | false =>
    unfold delta
    rw [h]
    cases h2 : Nat.beq j i with
    | false => rfl
    | true =>
      have heq := Nat.eq_of_beq_eq_true h2
      rw [heq, n_beq_refl] at h
      exact Bool.noConfusion h

theorem sumN_delta_mul (n j : Nat) (hj : j < n) (f : Nat → Int) :
    sumN n (fun i => delta i j * f i) = f j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ k ih =>
    change sumN k (fun i => delta i j * f i) + delta k j * f k = f j
    cases n_lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt =>
      have hne : k ≠ j := fun heq => n_lt_irrefl k (heq ▸ hlt)
      rw [ih hlt, delta_ne hne, z_zero_mul, z_add_zero]
    | inr heq =>
      have hz : sumN k (fun i => delta i j * f i) = 0 := by
        rw [← sumN_zero k]
        apply sumN_congr
        intro i hi
        have hne : i ≠ j := fun h' => n_lt_irrefl k ((h'.trans heq) ▸ hi)
        rw [delta_ne hne, z_zero_mul]
      rw [hz, z_zero_add, heq, delta_self, z_one_mul]

theorem sumN_mul_delta (n j : Nat) (hj : j < n) (f : Nat → Int) :
    sumN n (fun i => f i * delta i j) = f j := by
  have h := sumN_delta_mul n j hj f
  have hc : sumN n (fun i => f i * delta i j) = sumN n (fun i => delta i j * f i) :=
    sumN_congr (fun i _ => z_mul_comm (f i) (delta i j))
  exact hc.trans h

theorem sumN_delta_right (n j : Nat) (hj : j < n) (f : Nat → Int) :
    sumN n (fun i => delta j i * f i) = f j := by
  have hc : sumN n (fun i => delta j i * f i) = sumN n (fun i => delta i j * f i) :=
    sumN_congr (fun i _ => congrArg (· * f i) (delta_symm j i))
  exact hc.trans (sumN_delta_mul n j hj f)

end HoffmanDelsarte
